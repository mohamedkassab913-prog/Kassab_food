import dotenv from 'dotenv';
dotenv.config();

import express, { type Request, type Response, type NextFunction } from 'express';
import fs from 'fs';
import path from 'path';
import { createServer as createViteServer } from 'vite';
import {
  hashPassword,
  makeId,
  normalizePhone,
  safeCompareText,
  sanitizeText,
  sanitizeUrl,
  signSessionToken,
  verifyPassword,
  verifySessionToken,
} from './server/auth';
import {
  BACKUPS_DIR,
  DEFAULT_COMPANY_EXTRA,
  DEFAULT_FACEBOOK_PAGES,
  DEFAULT_PAYMENT_SETTINGS,
  RECEIPTS_DIR,
  UPLOADS_DIR,
  ensureDirectories,
  getDb,
  pushNotification,
  recordAudit,
  saveDb,
  toPublicUser,
} from './server/db';
import { evaluateCart, getGiftAvailable } from './server/engine';
import {
  ORDER_STATUS_LABELS,
  PAYMENT_METHOD_LABELS,
  PAYMENT_STATUS_LABELS,
  type CustomerType,
  type DbUser,
  type DeliveryZone,
  type OrderStatus,
  type PaymentMethod,
  type PaymentStatus,
  type Product,
  type ProductWithDetails,
  type PublicUser,
  type UserRole,
} from './src/shared/types';

ensureDirectories();

const app = express();
const PORT = Number(process.env.PORT) || 3000;

app.use(express.json({ limit: '8mb' }));

// Security headers for iframe compatibility
app.use((_req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
  next();
});

// Serve uploaded real packaging photos safely inside UPLOADS_DIR
app.use('/uploads', express.static(UPLOADS_DIR, { fallthrough: true }));

interface AuthedRequest extends Request {
  authUser?: DbUser;
}

function attachUser(req: AuthedRequest, _res: Response, next: NextFunction): void {
  const header = req.headers.authorization;
  if (header && header.startsWith('Bearer ')) {
    const token = header.slice(7).trim();
    const payload = verifySessionToken(token);
    if (payload) {
      const db = getDb();
      const user = db.users.find((u) => u.id === payload.sub && u.status !== 'suspended');
      if (user) req.authUser = user;
    }
  }
  next();
}

function requireAuth(req: AuthedRequest, res: Response, next: NextFunction): void {
  if (!req.authUser) {
    res.status(401).json({ error: 'يرجى تسجيل الدخول أولاً.' });
    return;
  }
  next();
}

function requireRoles(...roles: UserRole[]) {
  return (req: AuthedRequest, res: Response, next: NextFunction): void => {
    if (!req.authUser) {
      res.status(401).json({ error: 'يرجى تسجيل الدخول أولاً.' });
      return;
    }
    if (!roles.includes(req.authUser.role)) {
      res.status(403).json({ error: 'ليس لديك صلاحية تنفيذ هذا الإجراء.' });
      return;
    }
    next();
  };
}

app.use(attachUser);

function isAdminConfigured(): boolean {
  const envPass = (process.env.ADMIN_PASSCODE || '').trim();
  const db = getDb();
  return envPass.length > 0 || Boolean(db.companySettings.adminClaimedHash);
}

const AUTO_READY_MS = 6 * 60 * 60 * 1000; // 6 hours -> ready
const AUTO_OUT_FOR_DELIVERY_MS = 24 * 60 * 60 * 1000; // 24 hours -> out_for_delivery (or immediately on agent assignment)
const AUTO_DELIVERED_AFTER_OUT_MS = 12 * 60 * 60 * 1000; // 12 hours after out_for_delivery -> delivered (~36h total, within 24-48h)
const TERMINAL_OR_HOLD_STATUSES: OrderStatus[] = [
  'cancelled',
  'returned',
  'delivered',
  'failed_delivery',
  'delayed',
];

function computeEstimatedDeliveryIso(order: {
  createdAt: string;
  outForDeliveryAt?: string | null;
  estimatedDeliveryAt?: string | null;
}): string {
  const createdMs = Date.parse(order.createdAt);
  const outMs = order.outForDeliveryAt ? Date.parse(order.outForDeliveryAt) : NaN;
  if (Number.isFinite(outMs)) {
    return new Date(outMs + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
  }
  if (order.estimatedDeliveryAt && Number.isFinite(Date.parse(order.estimatedDeliveryAt))) {
    return order.estimatedDeliveryAt;
  }
  if (Number.isFinite(createdMs)) {
    return new Date(createdMs + AUTO_OUT_FOR_DELIVERY_MS + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
  }
  return new Date(Date.now() + AUTO_OUT_FOR_DELIVERY_MS + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
}

function finalizeDeliveredOrder(
  db: ReturnType<typeof getDb>,
  order: ReturnType<typeof getDb>['orders'][number],
  ts: string,
  actorName: string,
): void {
  // Deduct inventory once if not yet deducted
  if (!order.inventoryDeducted) {
    const items = db.orderItems.filter((oi) => oi.orderId === order.id && !oi.isGift);
    for (const oi of items) {
      const inv = db.inventory.find((i) => i.productId === oi.productId);
      if (inv && inv.onHand >= oi.quantity) {
        inv.onHand -= oi.quantity;
        inv.reserved = Math.max(0, inv.reserved - oi.quantity);
        inv.updatedAt = ts;
        db.stockMovements.unshift({
          id: makeId('mov'),
          inventoryId: inv.id,
          productId: oi.productId,
          ownerType: inv.ownerType,
          traderId: inv.traderId,
          type: 'out',
          quantity: oi.quantity,
          referenceOrderId: order.id,
          note: `صرف مخزون للطلب ${order.orderNumber}`,
          createdBy: actorName,
          createdAt: ts,
        });
      }
    }
    order.inventoryDeducted = true;
  }

  const del = db.deliveries.find((d) => d.orderId === order.id);
  if (del) {
    del.status = 'delivered';
    del.deliveredAt = ts;
    del.updatedAt = ts;
  }
  for (const rtx of db.rewardTransactions.filter((r) => r.orderId === order.id && r.status === 'reserved')) {
    rtx.status = 'granted';
    const gInv = db.giftInventory.find((g) => g.rewardId === rtx.rewardId);
    if (gInv) {
      gInv.onHand = Math.max(0, gInv.onHand - rtx.quantity);
      gInv.reserved = Math.max(0, gInv.reserved - rtx.quantity);
    }
    const rule = db.rewardRules.find((rr) => rr.id === rtx.ruleId);
    if (rule) rule.grantedCount += 1;
  }
  if (order.traderId && !order.commissionCalculated && order.total !== null && order.total > 0) {
    const trader = db.traders.find((t) => t.id === order.traderId);
    if (trader) {
      const level = db.traderLevels.find((l) => l.id === trader.levelId);
      let commissionAmount = 0;
      let ruleType: 'percentage' | 'fixed' = 'percentage';
      let rateOrAmount = 0;
      if (trader.fixedCommission && trader.fixedCommission > 0) {
        ruleType = 'fixed';
        rateOrAmount = trader.fixedCommission;
        commissionAmount = trader.fixedCommission;
      } else {
        const rate = trader.customCommissionRate ?? level?.commissionRatePercent ?? 0;
        rateOrAmount = rate;
        commissionAmount = Number(((order.total * rate) / 100).toFixed(2));
      }

      db.commissions.unshift({
        id: makeId('com'),
        orderId: order.id,
        orderNumber: order.orderNumber,
        traderId: trader.id,
        levelId: trader.levelId,
        ruleType,
        rateOrAmount,
        eligibleSales: order.total,
        commissionAmount,
        status: 'eligible',
        createdAt: ts,
      });
      db.financialTransactions.unshift({
        id: makeId('ftx'),
        traderId: trader.id,
        orderId: order.id,
        type: 'sale',
        direction: 'credit',
        amount: order.total,
        reason: `مبيعات مكتملة تلقائياً للطلب ${order.orderNumber}`,
        referenceId: order.id,
        createdByUserId: 'system',
        createdByName: actorName,
        createdAt: ts,
      });
      if (commissionAmount > 0) {
        db.financialTransactions.unshift({
          id: makeId('ftx'),
          traderId: trader.id,
          orderId: order.id,
          type: 'commission',
          direction: 'debit',
          amount: commissionAmount,
          reason: `عمولة منصة كساب للطلب ${order.orderNumber}`,
          referenceId: order.id,
          createdByUserId: 'system',
          createdByName: actorName,
          createdAt: ts,
        });
      }
      const monthKey = ts.slice(0, 7);
      let salesRec = db.traderSales.find((s) => s.traderId === trader.id && s.monthKey === monthKey);
      if (!salesRec) {
        salesRec = {
          id: makeId('tsl'),
          traderId: trader.id,
          monthKey,
          totalSales: 0,
          completedOrders: 0,
          totalCommission: 0,
          rewardStatus: 'قيد التقدم',
        };
        db.traderSales.push(salesRec);
      }
      salesRec.totalSales = Number((salesRec.totalSales + order.total).toFixed(2));
      salesRec.completedOrders += 1;
      salesRec.totalCommission = Number((salesRec.totalCommission + commissionAmount).toFixed(2));
      order.commissionCalculated = true;
    }
  }
}

function advanceAutomatedOrders(db: ReturnType<typeof getDb>): boolean {
  const now = Date.now();
  let changed = false;

  for (const order of db.orders) {
    if (TERMINAL_OR_HOLD_STATUSES.includes(order.status)) continue;

    const createdMs = Date.parse(order.createdAt);
    if (!Number.isFinite(createdMs)) continue;
    const elapsed = now - createdMs;

    // Stage 1 -> 2: After 15 min, preparing -> ready
    if (
      ['received', 'reviewing', 'confirmed', 'preparing'].includes(order.status) &&
      elapsed >= AUTO_READY_MS &&
      elapsed < AUTO_OUT_FOR_DELIVERY_MS
    ) {
      const ts = new Date(createdMs + AUTO_READY_MS).toISOString();
      order.status = 'ready';
      order.estimatedDeliveryAt = computeEstimatedDeliveryIso(order);
      order.updatedAt = ts;
      db.orderStatusHistory.unshift({
        id: makeId('hist'),
        orderId: order.id,
        status: 'ready',
        note: 'انتقل الطلب تلقائياً إلى: جاهز للتوصيل (مرحلة التجهيز والمراجعة).',
        updatedByUserId: 'system',
        updatedByName: 'النظام التلقائي',
        createdAt: ts,
      });
      changed = true;
      continue;
    }

    // Stage 2 -> 3: After 30 min, auto-transition to out_for_delivery
    if (
      ['received', 'reviewing', 'confirmed', 'preparing', 'ready'].includes(order.status) &&
      elapsed >= AUTO_OUT_FOR_DELIVERY_MS
    ) {
      const outIso = order.outForDeliveryAt || new Date(createdMs + AUTO_OUT_FOR_DELIVERY_MS).toISOString();
      order.status = 'out_for_delivery';
      order.outForDeliveryAt = outIso;
      order.estimatedDeliveryAt = new Date(Date.parse(outIso) + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
      order.updatedAt = outIso;
      db.orderStatusHistory.unshift({
        id: makeId('hist'),
        orderId: order.id,
        status: 'out_for_delivery',
        note: 'تحوّل الطلب تلقائياً إلى: خرج مع المندوب.',
        updatedByUserId: 'system',
        updatedByName: 'النظام التلقائي',
        createdAt: outIso,
      });
      changed = true;
    }

    // Stage 3 -> 4: After 2 hours from out_for_delivery -> delivered (+ auto mark COD paid)
    if (order.status === 'out_for_delivery' || order.status === 'on_the_way') {
      const outIso = order.outForDeliveryAt || new Date(createdMs + AUTO_OUT_FOR_DELIVERY_MS).toISOString();
      const outMs = Date.parse(outIso);
      if (Number.isFinite(outMs) && now - outMs >= AUTO_DELIVERED_AFTER_OUT_MS) {
        const ts = new Date(outMs + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
        order.outForDeliveryAt = outIso;
        order.status = 'delivered';
        order.estimatedDeliveryAt = ts;
        order.updatedAt = ts;

        finalizeDeliveredOrder(db, order, ts, 'النظام التلقائي');

        const pm: PaymentMethod = order.paymentMethod || 'cod';
        if (pm === 'cod') {
          order.paymentStatus = 'verified';
          order.paymentVerifiedBy = 'النظام التلقائي';
          order.paymentVerifiedAt = ts;
          order.paymentNote = order.paymentNote || 'تم تحديث الدفع تلقائياً عند إتمام التسليم.';
        }

        db.orderStatusHistory.unshift({
          id: makeId('hist'),
          orderId: order.id,
          status: 'delivered',
          note:
            pm === 'cod'
              ? 'تم تحديث الطلب تلقائياً إلى: تم التسليم وتم تأكيد الدفع.'
              : 'تم تحديث الطلب تلقائياً إلى: تم التسليم (يرجى تأكيد استلام التحويل من الإدارة إن لم يؤكد بعد).',
          updatedByUserId: 'system',
          updatedByName: 'النظام التلقائي',
          createdAt: ts,
        });
        changed = true;
      }
    }
  }

  if (changed) {
    saveDb(db);
  }
  return changed;
}

// Run automatic order progression check every 60 seconds
setInterval(() => {
  try {
    advanceAutomatedOrders(getDb());
  } catch (err) {
    console.error('Auto order progression error:', err);
  }
}, 60 * 1000).unref();

const SAFE_ID_RE = /^[a-zA-Z0-9_-]{3,80}$/;

function saveReceiptForOrder(orderId: string, dataUrl: string): string | null {
  if (!SAFE_ID_RE.test(orderId)) return null;
  const match = /^data:image\/(png|jpeg|jpg|webp);base64,([A-Za-z0-9+/=]+)$/.exec(dataUrl);
  if (!match) {
    throw new Error('صيغة صورة الإيصال غير مدعومة (PNG / JPG / WEBP فقط).');
  }
  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const buffer = Buffer.from(match[2], 'base64');
  if (buffer.length > 5 * 1024 * 1024) {
    throw new Error('حجم صورة الإيصال يجب ألا يتجاوز 5 ميجابايت.');
  }
  // Remove any previous receipt for this order inside RECEIPTS_DIR
  for (const oldExt of ['png', 'jpg', 'webp']) {
    const oldPath = path.resolve(RECEIPTS_DIR, `rcpt_${orderId}.${oldExt}`);
    if (oldPath.startsWith(RECEIPTS_DIR + path.sep) && fs.existsSync(oldPath)) {
      fs.unlinkSync(oldPath);
    }
  }
  const targetPath = path.resolve(RECEIPTS_DIR, `rcpt_${orderId}.${ext}`);
  if (!targetPath.startsWith(RECEIPTS_DIR + path.sep)) {
    throw new Error('مسار حفظ الإيصال غير صالح.');
  }
  fs.writeFileSync(targetPath, buffer);
  return `/api/orders/${orderId}/receipt?v=${Date.now()}`;
}

function findReceiptFile(orderId: string): { filePath: string; contentType: string } | null {
  if (!SAFE_ID_RE.test(orderId)) return null;
  const mimeMap: Record<string, string> = {
    png: 'image/png',
    jpg: 'image/jpeg',
    webp: 'image/webp',
  };
  for (const ext of ['png', 'jpg', 'webp']) {
    const candidate = path.resolve(RECEIPTS_DIR, `rcpt_${orderId}.${ext}`);
    if (candidate.startsWith(RECEIPTS_DIR + path.sep) && fs.existsSync(candidate)) {
      return { filePath: candidate, contentType: mimeMap[ext] };
    }
  }
  return null;
}

function enrichProducts(products: Product[]): ProductWithDetails[] {
  const db = getDb();
  return products.map((p) => {
    const category = db.categories.find((c) => c.id === p.categoryId);
    const brand = db.brands.find((b) => b.id === p.brandId);
    const store = p.storeId ? db.partnerStores.find((s) => s.id === p.storeId) : undefined;
    const images = db.productImages
      .filter((img) => img.productId === p.id)
      .sort((a, b) => (b.isPrimary ? 1 : 0) - (a.isPrimary ? 1 : 0) || a.sortOrder - b.sortOrder);
    const inv = db.inventory.find((i) => i.productId === p.id);
    const onHand = inv ? inv.onHand : 0;
    const reserved = inv ? inv.reserved : 0;
    const available = Math.max(0, onHand - reserved);
    const offerIds = db.offerProducts.filter((op) => op.productId === p.id).map((op) => op.offerId);
    const activeOfferTitles = db.offers
      .filter((o) => o.status === 'active' && offerIds.includes(o.id))
      .map((o) => o.title);

    return {
      ...p,
      categoryName: category?.name || 'غير مصنف',
      brandName: brand?.name || 'KASSAB',
      storeName: store?.name || 'متجر شركة كساب الرسمي',
      images,
      stock: {
        inventoryId: inv?.id || '',
        onHand,
        reserved,
        available,
        reorderLevel: inv?.reorderLevel ?? 10,
      },
      activeOfferTitles,
    };
  });
}

// ---------- PUBLIC COMPANY INFO & BOOTSTRAP ----------
app.get('/api/company', (_req, res) => {
  const db = getDb();
  const s = db.companySettings;
  res.json({
    name: s.name,
    arabicName: s.arabicName,
    tagline: s.tagline,
    address: s.address,
    phone: s.phone,
    googleMapsUrl: s.googleMapsUrl,
    website: s.website,
    solitaireYoutube: s.solitaireYoutube,
    facebookPages:
      Array.isArray(s.facebookPages) && s.facebookPages.length > 0
        ? s.facebookPages
        : DEFAULT_FACEBOOK_PAGES,
    wholesaleZones: s.wholesaleZones,
    retailZone: s.retailZone,
    deliveryZones: (db.deliveryZones || []).filter((z) => z.active),
    about: s.about || DEFAULT_COMPANY_EXTRA.about,
    vision: s.vision || DEFAULT_COMPANY_EXTRA.vision,
    mission: s.mission || DEFAULT_COMPANY_EXTRA.mission,
    goals: s.goals || DEFAULT_COMPANY_EXTRA.goals,
    workingHours: s.workingHours || DEFAULT_COMPANY_EXTRA.workingHours,
    privacyPolicy: s.privacyPolicy || DEFAULT_COMPANY_EXTRA.privacyPolicy,
    termsPolicy: s.termsPolicy || DEFAULT_COMPANY_EXTRA.termsPolicy,
    returnPolicy: s.returnPolicy || DEFAULT_COMPANY_EXTRA.returnPolicy,
    adminConfigured: isAdminConfigured(),
    paymentSettings: s.paymentSettings || { ...DEFAULT_PAYMENT_SETTINGS },
  });
});

app.get('/api/download-site', (_req, res) => {
  const standalonePath = path.resolve(process.cwd(), 'data', 'standalone', 'index.html');
  if (!fs.existsSync(standalonePath)) {
    res.status(404).json({ error: 'ملف الموقع المستقل غير جاهز حالياً.' });
    return;
  }
  res.setHeader('Content-Type', 'text/html; charset=utf-8');
  res.setHeader('Content-Disposition', 'attachment; filename="index.html"');
  res.setHeader('Cache-Control', 'no-store');
  res.sendFile(standalonePath);
});

app.get('/api/catalog', (req: AuthedRequest, res) => {
  const db = getDb();
  const includeAll = req.authUser && ['admin', 'sales', 'warehouse'].includes(req.authUser.role);
  const products = includeAll
    ? db.products
    : db.products.filter((p) => p.active && p.approvalStatus === 'approved');
  const offers = db.offers.filter((o) => o.status === 'active');
  const rewardRules = db.rewardRules
    .filter((rr) => rr.active)
    .map((rr) => {
      const reward = db.rewards.find((r) => r.id === rr.rewardId && r.active);
      return reward
        ? {
            ...rr,
            rewardName: reward.name,
            rewardImage: reward.imageUrl,
            illustrativeValue: reward.illustrativeValue,
            availableStock: getGiftAvailable(db, reward.id),
          }
        : null;
    })
    .filter(Boolean);
  const partnerStores = db.partnerStores.filter((s) => s.active);

  res.json({
    categories: db.categories.filter((c) => c.active).sort((a, b) => a.sortOrder - b.sortOrder),
    brands: db.brands.filter((b) => b.active),
    products: enrichProducts(products),
    offers,
    rewardRules,
    partnerStores,
    traderLevels: db.traderLevels,
  });
});

// ---------- AUTH ----------
app.post('/api/auth/setup-admin', (req, res) => {
  const envPass = (process.env.ADMIN_PASSCODE || '').trim();
  const db = getDb();
  if (envPass.length > 0) {
    res.status(409).json({ error: 'تم ضبط رمز الإدارة عبر إعدادات الخادم (ADMIN_PASSCODE).' });
    return;
  }
  if (db.companySettings.adminClaimedHash) {
    res.status(409).json({ error: 'تم تفعيل حساب مدير النظام مسبقاً.' });
    return;
  }

  const name = sanitizeText(req.body?.name, 120) || 'مدير النظام';
  const email = sanitizeText(req.body?.email, 160).toLowerCase();
  const phone = sanitizeText(req.body?.phone, 30) || '01060443661';
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (!email || !email.includes('@')) {
    res.status(400).json({ error: 'يرجى إدخال بريد إلكتروني صحيح.' });
    return;
  }
  if (password.length < 8) {
    res.status(400).json({ error: 'يجب أن لا تقل كلمة المرور عن 8 أحرف.' });
    return;
  }

  const { hash, salt } = hashPassword(password);
  const ts = new Date().toISOString();
  const adminUser: DbUser = {
    id: makeId('usr'),
    name,
    email,
    phone,
    whatsapp: phone,
    role: 'admin',
    customerType: 'strategic_partner',
    governorate: 'القليوبية',
    city: 'شبين القناطر',
    address: db.companySettings.address,
    addresses: [],
    status: 'active',
    createdAt: ts,
    passwordHash: hash,
    passwordSalt: salt,
  };
  db.users.push(adminUser);
  db.companySettings.adminClaimedHash = hash;
  db.companySettings.adminClaimedSalt = salt;
  db.companySettings.adminClaimedEmail = email;
  db.companySettings.setupCompletedAt = ts;
  recordAudit(db, adminUser, 'CLAIM_ADMIN', 'User', adminUser.id, 'تم تفعيل حساب مدير النظام لأول مرة.');
  saveDb(db);

  const token = signSessionToken(adminUser);
  res.status(201).json({ token, user: toPublicUser(adminUser) });
});

app.post('/api/auth/register', (req, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 120);
  const rawEmail = sanitizeText(req.body?.email, 160).toLowerCase();
  const rawPhone = sanitizeText(req.body?.phone, 30);
  const rawWhatsapp = sanitizeText(req.body?.whatsapp, 30);
  const normPhone = normalizePhone(rawPhone);
  const normWhatsapp = normalizePhone(rawWhatsapp) || normPhone;
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  const governorate = sanitizeText(req.body?.governorate, 80) || 'القليوبية';
  const city = sanitizeText(req.body?.city, 80) || 'شبين القناطر';
  const address = sanitizeText(req.body?.address, 260);
  const rawType = req.body?.customerType;
  const customerType: CustomerType = ['retail', 'wholesale', 'distributor', 'strategic_partner'].includes(rawType)
    ? rawType
    : 'retail';

  if (!name || normPhone.length < 8) {
    res.status(400).json({ error: 'يرجى إدخال الاسم ورقم هاتف صحيح.' });
    return;
  }
  if (rawEmail && !rawEmail.includes('@')) {
    res.status(400).json({ error: 'صيغة البريد الإلكتروني غير صحيحة.' });
    return;
  }
  if (password.length < 4) {
    res.status(400).json({ error: 'يجب أن لا تقل كلمة المرور عن 4 أحرف أو أرقام.' });
    return;
  }
  if (db.users.some((u) => normalizePhone(u.phone) === normPhone)) {
    res.status(409).json({ error: 'رقم الهاتف مسجل بالفعل. يمكنك تسجيل الدخول مباشرة.' });
    return;
  }
  if (rawEmail && db.users.some((u) => u.email && u.email.toLowerCase() === rawEmail)) {
    res.status(409).json({ error: 'البريد الإلكتروني مسجل بالفعل.' });
    return;
  }

  const { hash, salt } = hashPassword(password);
  const ts = new Date().toISOString();
  const user: DbUser = {
    id: makeId('usr'),
    name,
    email: rawEmail || '',
    phone: normPhone,
    whatsapp: normWhatsapp,
    role: 'customer',
    customerType,
    governorate,
    city,
    address,
    addresses: address
      ? [{ id: makeId('addr'), label: 'العنوان الرئيسي', governorate, city, address }]
      : [],
    status: 'active',
    createdAt: ts,
    passwordHash: hash,
    passwordSalt: salt,
  };
  db.users.push(user);
  db.customers.push({
    id: makeId('cust'),
    userId: user.id,
    customerType,
    governorate,
    city,
    address,
    createdAt: ts,
  });
  recordAudit(db, user, 'REGISTER_CUSTOMER', 'User', user.id, `تسجيل عميل جديد (${customerType}).`);
  saveDb(db);

  const token = signSessionToken(user);
  res.status(201).json({ token, user: toPublicUser(user) });
});

app.post('/api/auth/login', (req, res) => {
  const db = getDb();
  const rawIdentifier =
    sanitizeText(req.body?.identifier, 160) ||
    sanitizeText(req.body?.phone, 160) ||
    sanitizeText(req.body?.email, 160);
  const identifierEmail = rawIdentifier.toLowerCase();
  const identifierPhone = normalizePhone(rawIdentifier);
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (!rawIdentifier || !password) {
    res.status(400).json({ error: 'أدخل رقم الهاتف أو البريد الإلكتروني وكلمة المرور.' });
    return;
  }

  // Match by normalized phone/whatsapp OR case-insensitive email (keeps Admin email login working)
  const user = identifierEmail.includes('@')
    ? db.users.find((u) => u.email && u.email.toLowerCase() === identifierEmail)
    : db.users.find(
        (u) =>
          (identifierPhone.length >= 8 &&
            (normalizePhone(u.phone) === identifierPhone ||
              normalizePhone(u.whatsapp) === identifierPhone)) ||
          (u.email && u.email.toLowerCase() === identifierEmail),
      );

  // Env ADMIN_PASSCODE override check
  const envPass = (process.env.ADMIN_PASSCODE || '').trim();
  const trimmedPassword = password.trim();
  if (envPass && safeCompareText(trimmedPassword, envPass) && (!user || user.role === 'admin')) {
    let admin = user;
    if (!admin && (identifierEmail.includes('@') || identifierPhone.length >= 8)) {
      const adminEmail = identifierEmail.includes('@') ? identifierEmail : '';
      const adminPhone = identifierPhone.length >= 8 ? identifierPhone : db.companySettings.phone;
      const { hash, salt } = hashPassword(trimmedPassword);
      admin = {
        id: makeId('usr'),
        name: 'مدير النظام',
        email: adminEmail,
        phone: adminPhone,
        whatsapp: adminPhone,
        role: 'admin',
        customerType: 'strategic_partner',
        governorate: 'القليوبية',
        city: 'شبين القناطر',
        address: db.companySettings.address,
        addresses: [],
        status: 'active',
        createdAt: new Date().toISOString(),
        passwordHash: hash,
        passwordSalt: salt,
      };
      db.users.push(admin);
      saveDb(db);
    }
    if (admin) {
      const token = signSessionToken(admin);
      res.json({ token, user: toPublicUser(admin) });
      return;
    }
  }

  if (!user || !verifyPassword(password, user.passwordSalt, user.passwordHash)) {
    res.status(401).json({ error: 'بيانات الدخول غير صحيحة.' });
    return;
  }
  if (user.status === 'suspended') {
    res.status(403).json({ error: 'الحساب موقوف مؤقتاً. تواصل مع خدمة العملاء.' });
    return;
  }

  const token = signSessionToken(user);
  res.json({ token, user: toPublicUser(user) });
});

app.get('/api/auth/me', requireAuth, (req: AuthedRequest, res) => {
  res.json({ user: toPublicUser(req.authUser!) });
});

app.patch('/api/auth/profile', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = db.users.find((u) => u.id === req.authUser!.id);
  if (!user) {
    res.status(404).json({ error: 'المستخدم غير موجود.' });
    return;
  }
  if (req.body?.name) user.name = sanitizeText(req.body.name, 120);
  if (req.body?.phone) user.phone = sanitizeText(req.body.phone, 30);
  if (req.body?.whatsapp) user.whatsapp = sanitizeText(req.body.whatsapp, 30);
  if (req.body?.governorate) user.governorate = sanitizeText(req.body.governorate, 80);
  if (req.body?.city) user.city = sanitizeText(req.body.city, 80);
  if (req.body?.address !== undefined) user.address = sanitizeText(req.body.address, 260);
  if (Array.isArray(req.body?.addresses)) {
    user.addresses = req.body.addresses.slice(0, 10).map((a: Record<string, unknown>) => ({
      id: typeof a.id === 'string' && a.id ? a.id : makeId('addr'),
      label: sanitizeText(a.label, 60) || 'عنوان',
      governorate: sanitizeText(a.governorate, 80),
      city: sanitizeText(a.city, 80),
      address: sanitizeText(a.address, 260),
      mapsUrl: sanitizeUrl(a.mapsUrl),
    }));
  }
  saveDb(db);
  res.json({ user: toPublicUser(user) });
});

// ---------- CART EVALUATION ----------
app.post('/api/cart/evaluate', (req: AuthedRequest, res) => {
  const db = getDb();
  const items = Array.isArray(req.body?.items) ? req.body.items : [];
  const couponCode = typeof req.body?.couponCode === 'string' ? req.body.couponCode : '';
  const deliveryZoneId = typeof req.body?.deliveryZoneId === 'string' ? req.body.deliveryZoneId : '';
  const orderType: 'retail' | 'wholesale' = req.body?.orderType === 'wholesale' ? 'wholesale' : 'retail';
  const customerType: CustomerType = req.authUser?.customerType || (orderType === 'wholesale' ? 'wholesale' : 'retail');
  const role = req.authUser?.role || 'customer';
  const result = evaluateCart(db, items, { customerType, role, couponCode });

  const zone = deliveryZoneId
    ? (db.deliveryZones || []).find((z) => z.id === deliveryZoneId && z.active)
    : null;
  let deliveryFee = 0;
  let minOrderAmount = 0;
  let freeDeliveryRemaining: number | null = null;
  let zoneError: string | null = null;
  if (deliveryZoneId && !zone) {
    zoneError = 'منطقة التوصيل المختارة غير مفعلة حالياً.';
  } else if (zone) {
    if (orderType === 'retail' && !zone.allowRetail) {
      zoneError = 'هذه المنطقة متاحة لطلبات الجملة والموزعين فقط.';
    } else if (orderType === 'wholesale' && !zone.allowWholesale) {
      zoneError = 'هذه المنطقة غير مفعلة لطلبات الجملة حالياً.';
    } else {
      minOrderAmount = zone.minOrderAmount || 0;
      const baseFee = Number(zone.deliveryFee) || 0;
      if (zone.freeDeliveryThreshold && zone.freeDeliveryThreshold > 0 && result.total !== null) {
        if (result.total >= zone.freeDeliveryThreshold) {
          deliveryFee = 0;
          freeDeliveryRemaining = 0;
        } else {
          deliveryFee = baseFee;
          freeDeliveryRemaining = Number((zone.freeDeliveryThreshold - result.total).toFixed(2));
        }
      } else {
        deliveryFee = baseFee;
      }
    }
  }

  res.json({
    ...result,
    deliveryFee,
    minOrderAmount,
    freeDeliveryRemaining,
    zoneError,
    finalTotal: result.total !== null ? Number((result.total + deliveryFee).toFixed(2)) : null,
  });
});

// ---------- ORDERS ----------
app.post('/api/orders', (req: AuthedRequest, res) => {
  const db = getDb();
  const authUser = req.authUser;
  const rawItems = Array.isArray(req.body?.items) ? req.body.items : [];
  if (rawItems.length === 0) {
    res.status(400).json({ error: 'سلة المشتريات فارغة.' });
    return;
  }

  let actor: {
    id: string;
    name: string;
    phone: string;
    whatsapp: string;
    role: UserRole;
    customerType: CustomerType;
    governorate: string;
    city: string;
    address: string;
    isGuest: boolean;
  };

  if (authUser) {
    actor = {
      id: authUser.id,
      name: authUser.name,
      phone: authUser.phone,
      whatsapp: authUser.whatsapp || authUser.phone,
      role: authUser.role,
      customerType: authUser.customerType,
      governorate: authUser.governorate,
      city: authUser.city,
      address: authUser.address,
      isGuest: false,
    };
  } else {
    const guestName = sanitizeText(req.body?.guestName, 120);
    const guestPhone = normalizePhone(req.body?.guestPhone);
    const guestWhatsapp = normalizePhone(req.body?.guestWhatsapp) || guestPhone;
    if (!guestName || guestPhone.length < 8) {
      res.status(400).json({ error: 'يرجى إدخال الاسم ورقم الهاتف / الواتساب لإتمام الطلب.' });
      return;
    }
    actor = {
      id: `guest_${guestPhone}`,
      name: guestName,
      phone: guestPhone,
      whatsapp: guestWhatsapp,
      role: 'customer',
      customerType: req.body?.orderType === 'wholesale' ? 'wholesale' : 'retail',
      governorate: 'القليوبية',
      city: 'شبين القناطر',
      address: '',
      isGuest: true,
    };
  }

  const orderType: 'retail' | 'wholesale' =
    req.body?.orderType === 'wholesale' ||
    actor.role === 'trader' ||
    actor.customerType === 'wholesale' ||
    actor.customerType === 'distributor' ||
    actor.customerType === 'strategic_partner'
      ? 'wholesale'
      : 'retail';

  const governorate = sanitizeText(req.body?.governorate, 80) || actor.governorate || 'القليوبية';
  const city = sanitizeText(req.body?.city, 80) || actor.city || 'شبين القناطر';
  const deliveryAddress = sanitizeText(req.body?.deliveryAddress, 300) || actor.address;
  const mapsUrl = sanitizeUrl(req.body?.mapsUrl);
  const notes = sanitizeText(req.body?.notes, 500);
  const couponCode = sanitizeText(req.body?.couponCode, 40).toUpperCase();
  const paySettings = db.companySettings.paymentSettings || DEFAULT_PAYMENT_SETTINGS;
  const rawPayMethod = req.body?.paymentMethod;
  const paymentMethod: PaymentMethod =
    rawPayMethod === 'vodafone_cash' || rawPayMethod === 'bank_transfer' || rawPayMethod === 'cod'
      ? rawPayMethod
      : 'cod';
  if (paymentMethod === 'cod' && !paySettings.codEnabled) {
    res.status(400).json({ error: 'الدفع عند الاستلام غير متاح حالياً.' });
    return;
  }
  if (paymentMethod === 'vodafone_cash' && !paySettings.vodafoneCashEnabled) {
    res.status(400).json({ error: 'الدفع عبر فودافون كاش غير متاح حالياً.' });
    return;
  }
  if (paymentMethod === 'bank_transfer' && !paySettings.bankTransferEnabled) {
    res.status(400).json({ error: 'التحويل البنكي غير متاح حالياً.' });
    return;
  }
  const paymentReference = sanitizeText(req.body?.paymentReference, 120);
  const paymentSenderName = sanitizeText(req.body?.paymentSenderName, 120);
  const paymentProofDataUrl =
    typeof req.body?.paymentProofDataUrl === 'string' ? req.body.paymentProofDataUrl : '';

  if (!deliveryAddress) {
    res.status(400).json({ error: 'يرجى تحديد عنوان التوصيل قبل إرسال الطلب.' });
    return;
  }

  const evaluated = evaluateCart(db, rawItems, {
    customerType: actor.customerType,
    role: actor.role,
    couponCode,
  });

  if (evaluated.items.length === 0) {
    res.status(400).json({ error: 'لم يتم العثور على منتجات صالحة في السلة.' });
    return;
  }

  // Enforce stock limit when product is tracked as available/low_stock (not open on_request)
  for (const item of evaluated.items) {
    if (item.availability !== 'on_request' && item.quantity > item.availableStock) {
      res.status(400).json({
        error: `الكمية المطلوبة من «${item.productName}» تتجاوز المخزون المتاح (${item.availableStock}).`,
      });
      return;
    }
  }

  // Idempotency guard against double-clicking checkout
  const idempotencyKey = sanitizeText(req.body?.idempotencyKey, 80);
  if (idempotencyKey) {
    const duplicate = db.orders.find((o) => o.idempotencyKey === idempotencyKey);
    if (duplicate) {
      res.status(200).json({ order: duplicate, duplicate: true });
      return;
    }
  }

  // Dynamic delivery zone validation & fee calculation
  const deliveryZoneId = sanitizeText(req.body?.deliveryZoneId, 80) || null;
  let areaName = sanitizeText(req.body?.areaName, 120);
  let resolvedGovernorate = governorate;
  let resolvedCity = city;
  let deliveryFee = 0;
  if (deliveryZoneId) {
    const zone = (db.deliveryZones || []).find((z) => z.id === deliveryZoneId);
    if (!zone || !zone.active) {
      res.status(400).json({ error: 'منطقة التوصيل المختارة غير مفعلة حالياً.' });
      return;
    }
    if (orderType === 'retail' && !zone.allowRetail) {
      res.status(400).json({ error: 'هذه المنطقة متاحة لطلبات الجملة والموزعين فقط.' });
      return;
    }
    if (orderType === 'wholesale' && !zone.allowWholesale) {
      res.status(400).json({ error: 'هذه المنطقة غير مفعلة لطلبات الجملة حالياً.' });
      return;
    }
    if (zone.minOrderAmount > 0 && evaluated.total !== null && evaluated.total < zone.minOrderAmount) {
      res.status(400).json({
        error: `الحد الأدنى للطلب في منطقة «${zone.city}» هو ${zone.minOrderAmount} ج.م.`,
      });
      return;
    }
    resolvedGovernorate = zone.governorate;
    resolvedCity = zone.city;
    areaName = areaName || zone.area;
    deliveryFee =
      zone.freeDeliveryThreshold &&
      zone.freeDeliveryThreshold > 0 &&
      evaluated.total !== null &&
      evaluated.total >= zone.freeDeliveryThreshold
        ? 0
        : Number(zone.deliveryFee) || 0;
  }

  const ts = new Date().toISOString();
  const orderSeq = db.orders.length + 1;
  const orderNumber = `KSB-${new Date().getFullYear()}-${String(orderSeq).padStart(4, '0')}`;
  const orderId = makeId('ord');

  let paymentProofUrl = '';
  if (paymentProofDataUrl && paymentMethod !== 'cod') {
    try {
      paymentProofUrl = saveReceiptForOrder(orderId, paymentProofDataUrl) || '';
    } catch (err) {
      res.status(400).json({ error: err instanceof Error ? err.message : 'تعذر حفظ صورة الإيصال.' });
      return;
    }
  }

  const paymentStatus: PaymentStatus =
    paymentMethod !== 'cod' && (paymentReference || paymentProofUrl) ? 'pending_verification' : 'unpaid';

  const firstTrader = evaluated.items.find((i) => i.sourceType === 'trader')?.traderId ?? null;
  const storeId = firstTrader
    ? db.partnerStores.find((s) => s.traderId === firstTrader)?.id ?? null
    : null;

  const estimatedDeliveryAt = new Date(
    Date.parse(ts) + AUTO_OUT_FOR_DELIVERY_MS + AUTO_DELIVERED_AFTER_OUT_MS,
  ).toISOString();

  const finalTotal =
    evaluated.total !== null ? Number((evaluated.total + deliveryFee).toFixed(2)) : null;

  // Starts automatically in 'preparing' ("جاري تجهيز الطلب") — manual Admin override remains available!
  const order = {
    id: orderId,
    orderNumber,
    customerId: actor.id,
    customerName: actor.name,
    customerPhone: actor.phone,
    customerType: actor.customerType,
    storeId,
    traderId: firstTrader,
    orderType,
    governorate: resolvedGovernorate,
    city: resolvedCity,
    areaName,
    deliveryZoneId,
    deliveryAddress,
    mapsUrl,
    geoLat: null,
    geoLng: null,
    status: 'preparing' as OrderStatus,
    pricingPending: evaluated.pricingPending,
    subtotal: evaluated.subtotal,
    discountTotal: evaluated.discountTotal,
    deliveryFee,
    couponCode: evaluated.appliedCoupon?.code || '',
    appliedOfferIds: evaluated.appliedOffers.map((o) => o.id),
    earnedGifts: evaluated.earnedGifts,
    total: finalTotal,
    parentOrderNumber: sanitizeText(req.body?.parentOrderNumber, 40) || null,
    idempotencyKey: idempotencyKey || null,
    paymentMethod,
    paymentStatus,
    paymentReference: paymentMethod === 'cod' ? '' : paymentReference,
    paymentSenderName: paymentMethod === 'cod' ? '' : paymentSenderName,
    paymentProofUrl,
    paymentVerifiedBy: null,
    paymentVerifiedAt: null,
    paymentNote: '',
    notes,
    assignedAgentId: null,
    outForDeliveryAt: null,
    estimatedDeliveryAt,
    inventoryDeducted: false,
    commissionCalculated: false,
    createdAt: ts,
    updatedAt: ts,
  };

  db.orders.unshift(order);

  for (const item of evaluated.items) {
    db.orderItems.push({
      id: makeId('oi'),
      orderId,
      productId: item.productId,
      productName: item.productName,
      sourceType: item.sourceType,
      traderId: item.traderId,
      quantity: item.quantity,
      unitLabel: item.unitLabel,
      unitPrice: item.unitPrice,
      lineTotal: item.lineTotal,
      isGift: false,
    });
    // Reserve inventory
    const inv = db.inventory.find((i) => i.productId === item.productId);
    if (inv && inv.onHand > 0) {
      inv.reserved += item.quantity;
      inv.updatedAt = ts;
      db.stockMovements.unshift({
        id: makeId('mov'),
        inventoryId: inv.id,
        productId: item.productId,
        ownerType: inv.ownerType,
        traderId: inv.traderId,
        type: 'reserve',
        quantity: item.quantity,
        referenceOrderId: orderId,
        note: `حجز كمية للطلب ${orderNumber}`,
        createdBy: actor.name,
        createdAt: ts,
      });
    }
  }

  // Reserve gift stock & record reward transactions
  for (const gift of evaluated.earnedGifts) {
    const gInv = db.giftInventory.find((g) => g.rewardId === gift.rewardId);
    if (gInv) {
      gInv.reserved += gift.quantity;
      gInv.updatedAt = ts;
    }
    db.rewardTransactions.unshift({
      id: makeId('rtx'),
      orderId,
      customerId: actor.id,
      ruleId: gift.ruleId,
      rewardId: gift.rewardId,
      giftName: gift.name,
      quantity: gift.quantity,
      status: 'reserved',
      createdAt: ts,
    });
    db.orderItems.push({
      id: makeId('oi'),
      orderId,
      productId: gift.rewardId,
      productName: `هدية مجانية: ${gift.name}`,
      sourceType: 'kassab',
      traderId: null,
      quantity: gift.quantity,
      unitLabel: 'هدية',
      unitPrice: 0,
      lineTotal: 0,
      isGift: true,
    });
  }

  if (evaluated.appliedCoupon) {
    const c = db.coupons.find((cp) => cp.code === evaluated.appliedCoupon!.code);
    if (c) c.usedCount += 1;
  }
  for (const offId of order.appliedOfferIds) {
    const o = db.offers.find((of) => of.id === offId);
    if (o) o.usedCount += 1;
  }

  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId,
    status: 'preparing',
    note: order.pricingPending
      ? 'تم تسجيل الطلب وبدأ التجهيز تلقائياً (الأسعار النهائية تُحدَّد من الإدارة).'
      : 'تم تسجيل الطلب وبدأ التجهيز تلقائياً فوراً.',
    updatedByUserId: actor.id,
    updatedByName: actor.name,
    createdAt: ts,
  });

  if (!actor.isGuest) {
    pushNotification(db, `order_created_${orderId}`, 'تم تسجيل طلبك بنجاح', `طلبك رقم ${orderNumber} بانتظار مراجعة الإدارة.`, {
      userId: actor.id,
      linkView: 'orders',
    });
  }
  pushNotification(
    db,
    `admin_order_${orderId}`,
    actor.isGuest ? 'طلب زائر جديد بانتظار المراجعة' : 'طلب جديد بانتظار المراجعة',
    `الطلب ${orderNumber} من ${actor.name} (${actor.phone})`,
    {
      targetRole: 'admin',
      linkView: 'admin',
    },
  );

  recordAudit(
    db,
    actor,
    actor.isGuest ? 'CREATE_GUEST_ORDER' : 'CREATE_ORDER',
    'Order',
    orderId,
    actor.isGuest ? `إنشاء طلب زائر ${orderNumber} (${actor.name})` : `إنشاء طلب جديد ${orderNumber}`,
  );
  saveDb(db);

  res.status(201).json({ order, items: db.orderItems.filter((oi) => oi.orderId === orderId) });
});

app.get('/api/orders/track/:orderNumber', (req, res) => {
  const db = getDb();
  advanceAutomatedOrders(db);
  const num = sanitizeText(req.params.orderNumber, 40).toUpperCase();
  const order = db.orders.find((o) => o.orderNumber.toUpperCase() === num);
  if (!order) {
    res.status(404).json({ error: 'لم يتم العثور على طلب بهذا الرقم.' });
    return;
  }
  const pm: PaymentMethod = order.paymentMethod || 'cod';
  const ps: PaymentStatus = order.paymentStatus || 'unpaid';
  res.json({
    orderNumber: order.orderNumber,
    status: order.status,
    statusLabel: ORDER_STATUS_LABELS[order.status],
    orderType: order.orderType,
    governorate: order.governorate,
    city: order.city,
    pricingPending: order.pricingPending,
    total: order.total,
    paymentMethod: pm,
    paymentMethodLabel: PAYMENT_METHOD_LABELS[pm],
    paymentStatus: ps,
    paymentStatusLabel: PAYMENT_STATUS_LABELS[ps],
    earnedGifts: order.earnedGifts,
    outForDeliveryAt: order.outForDeliveryAt || null,
    estimatedDeliveryAt: computeEstimatedDeliveryIso(order),
    createdAt: order.createdAt,
    updatedAt: order.updatedAt,
    history: db.orderStatusHistory
      .filter((h) => h.orderId === order.id)
      .sort((a, b) => new Date(b.createdAt).getTime() - new Date(a.createdAt).getTime()),
  });
});

// Customer self-cancellation (strictly allowed only while order is 'received' or 'reviewing')
// Add items to an existing order (if still before 'ready') or create a linked new order
app.post('/api/orders/add-items', (req: AuthedRequest, res) => {
  const db = getDb();
  const orderNumber = sanitizeText(req.body?.orderNumber, 40).toUpperCase();
  const rawItems = Array.isArray(req.body?.items) ? req.body.items : [];
  const phoneInput = normalizePhone(req.body?.phone);
  if (!orderNumber || rawItems.length === 0) {
    res.status(400).json({ error: 'يرجى تحديد رقم الطلب والمنتجات المراد إضافتها.' });
    return;
  }

  const order = db.orders.find((o) => o.orderNumber.toUpperCase() === orderNumber);
  if (!order) {
    res.status(404).json({ error: 'لم يتم العثور على الطلب.' });
    return;
  }

  // Ownership check
  const isAdmin = req.authUser && ['admin', 'sales'].includes(req.authUser.role);
  const isOwnerUser = req.authUser && order.customerId === req.authUser.id;
  const isMatchingGuest =
    !req.authUser && phoneInput.length >= 8 && normalizePhone(order.customerPhone) === phoneInput;
  if (!isAdmin && !isOwnerUser && !isMatchingGuest) {
    res.status(403).json({ error: 'يرجى التحقق من رقم الهاتف المسجل على الطلب لإضافة منتجات إليه.' });
    return;
  }

  const ts = new Date().toISOString();
  const editableStatuses: OrderStatus[] = ['received', 'reviewing', 'confirmed', 'preparing'];
  const evalNew = evaluateCart(db, rawItems, {
    customerType: order.customerType,
    role: req.authUser?.role || 'customer',
  });
  if (evalNew.items.length === 0) {
    res.status(400).json({ error: 'لم يتم العثور على منتجات صالحة للإضافة.' });
    return;
  }

  if (editableStatuses.includes(order.status)) {
    for (const item of evalNew.items) {
      const existingLine = db.orderItems.find(
        (oi) => oi.orderId === order.id && !oi.isGift && oi.productId === item.productId,
      );
      if (existingLine) {
        existingLine.quantity += item.quantity;
        if (existingLine.unitPrice !== null) {
          existingLine.lineTotal = Number((existingLine.unitPrice * existingLine.quantity).toFixed(2));
        }
      } else {
        db.orderItems.push({
          id: makeId('oi'),
          orderId: order.id,
          productId: item.productId,
          productName: item.productName,
          sourceType: item.sourceType,
          traderId: item.traderId,
          quantity: item.quantity,
          unitLabel: item.unitLabel,
          unitPrice: item.unitPrice,
          lineTotal: item.lineTotal,
          isGift: false,
        });
      }
      const inv = db.inventory.find((i) => i.productId === item.productId);
      if (inv && inv.onHand > 0) {
        inv.reserved += item.quantity;
        inv.updatedAt = ts;
      }
    }

    const allItems = db.orderItems.filter((oi) => oi.orderId === order.id && !oi.isGift);
    const hasPending = allItems.some((oi) => oi.unitPrice === null || oi.lineTotal === null);
    order.pricingPending = hasPending;
    if (!hasPending) {
      const newSubtotal = allItems.reduce((s, oi) => s + (oi.lineTotal || 0), 0);
      order.subtotal = Number(newSubtotal.toFixed(2));
      const fee = order.deliveryFee || 0;
      order.total = Number(Math.max(0, newSubtotal - (order.discountTotal || 0) + fee).toFixed(2));
    }
    order.updatedAt = ts;

    db.orderStatusHistory.unshift({
      id: makeId('hist'),
      orderId: order.id,
      status: order.status,
      note: `تمت إضافة منتجات جديدة لنفس الطلب: ${evalNew.items.map((i) => `${i.productName} × ${i.quantity}`).join('، ')}`,
      updatedByUserId: req.authUser?.id || order.customerId,
      updatedByName: req.authUser?.name || order.customerName,
      createdAt: ts,
    });
    pushNotification(
      db,
      `order_add_${order.id}_${Date.now()}`,
      `تحديث طلب ${order.orderNumber}`,
      `أضاف العميل منتجات جديدة إلى الطلب ${order.orderNumber}.`,
      { targetRole: 'admin', linkView: 'admin' },
    );
    saveDb(db);
    res.json({ mode: 'updated', order, items: allItems });
    return;
  }

  // Already dispatched/ready — create a separate linked order preserving original
  const newSeq = db.orders.length + 1;
  const newOrderNumber = `KSB-${new Date().getFullYear()}-${String(newSeq).padStart(4, '0')}`;
  const newOrderId = makeId('ord');
  const deliveryFee = order.deliveryFee || 0;
  const newOrder = {
    ...order,
    id: newOrderId,
    orderNumber: newOrderNumber,
    parentOrderNumber: order.orderNumber,
    status: 'preparing' as OrderStatus,
    pricingPending: evalNew.pricingPending,
    subtotal: evalNew.subtotal,
    discountTotal: evalNew.discountTotal,
    deliveryFee,
    couponCode: '',
    appliedOfferIds: [],
    earnedGifts: [],
    total: evalNew.total !== null ? Number((evalNew.total + deliveryFee).toFixed(2)) : null,
    paymentStatus: 'unpaid' as PaymentStatus,
    paymentReference: '',
    paymentProofUrl: '',
    assignedAgentId: null,
    outForDeliveryAt: null,
    estimatedDeliveryAt: new Date(
      Date.parse(ts) + AUTO_OUT_FOR_DELIVERY_MS + AUTO_DELIVERED_AFTER_OUT_MS,
    ).toISOString(),
    inventoryDeducted: false,
    commissionCalculated: false,
    notes: `طلب إضافي مرتبط بالطلب السابق ${order.orderNumber}`,
    createdAt: ts,
    updatedAt: ts,
  };
  db.orders.unshift(newOrder);
  for (const item of evalNew.items) {
    db.orderItems.push({
      id: makeId('oi'),
      orderId: newOrderId,
      productId: item.productId,
      productName: item.productName,
      sourceType: item.sourceType,
      traderId: item.traderId,
      quantity: item.quantity,
      unitLabel: item.unitLabel,
      unitPrice: item.unitPrice,
      lineTotal: item.lineTotal,
      isGift: false,
    });
  }
  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId: newOrderId,
    status: 'preparing',
    note: `تم إنشاء طلب إضافي مستقل مرتبط بالطلب ${order.orderNumber} لأن الطلب الأصلي بدأ تجهيزه أو تسليمه.`,
    updatedByUserId: req.authUser?.id || order.customerId,
    updatedByName: req.authUser?.name || order.customerName,
    createdAt: ts,
  });
  pushNotification(
    db,
    `order_linked_${newOrderId}`,
    `طلب إضافي جديد ${newOrderNumber}`,
    `طلب إضافي مرتبط بالطلب ${order.orderNumber} من ${order.customerName}.`,
    { targetRole: 'admin', linkView: 'admin' },
  );
  saveDb(db);
  res.status(201).json({ mode: 'new_order', order: newOrder });
});

app.post('/api/orders/cancel', (req: AuthedRequest, res) => {
  const db = getDb();
  const authUser = req.authUser;
  const orderId = sanitizeText(req.body?.orderId, 80);
  const orderNumber = sanitizeText(req.body?.orderNumber, 40).toUpperCase();
  const phoneInput = normalizePhone(req.body?.phone);
  const reason = sanitizeText(req.body?.reason, 240);

  const order = orderId
    ? db.orders.find((o) => o.id === orderId)
    : orderNumber
      ? db.orders.find((o) => o.orderNumber.toUpperCase() === orderNumber)
      : undefined;

  if (!order) {
    res.status(404).json({ error: 'لم يتم العثور على الطلب.' });
    return;
  }

  // Ownership check: signed-in customer owns the order, OR guest supplies matching phone for a guest order
  const isOwner = Boolean(authUser && order.customerId === authUser.id);
  const isVerifiedGuest =
    !authUser &&
    order.customerId.startsWith('guest_') &&
    phoneInput.length >= 8 &&
    normalizePhone(order.customerPhone) === phoneInput;

  if (!isOwner && !isVerifiedGuest) {
    res.status(403).json({
      error: authUser
        ? 'غير مصرح لك بإلغاء هذا الطلب.'
        : 'يرجى إدخال رقم الهاتف المستخدم في الطلب لتأكيد الإلغاء.',
    });
    return;
  }

  if (order.status === 'cancelled') {
    res.status(409).json({ error: 'تم إلغاء هذا الطلب مسبقاً.' });
    return;
  }

  if (!['received', 'reviewing', 'preparing'].includes(order.status)) {
    res.status(409).json({
      error: 'لا يمكن إلغاء الطلب بعد جاهزيته أو خروجه للتوصيل. يرجى التواصل معنا عبر واتساب للمساعدة.',
    });
    return;
  }

  const ts = new Date().toISOString();
  order.status = 'cancelled';
  order.updatedAt = ts;

  // Release reserved inventory safely (only when not already deducted)
  const items = db.orderItems.filter((oi) => oi.orderId === order.id && !oi.isGift);
  for (const oi of items) {
    const inv = db.inventory.find((i) => i.productId === oi.productId);
    if (inv && !order.inventoryDeducted) {
      inv.reserved = Math.max(0, inv.reserved - oi.quantity);
      inv.updatedAt = ts;
    }
  }
  for (const rtx of db.rewardTransactions.filter((r) => r.orderId === order.id && r.status === 'reserved')) {
    rtx.status = 'cancelled';
    const gInv = db.giftInventory.find((g) => g.rewardId === rtx.rewardId);
    if (gInv) gInv.reserved = Math.max(0, gInv.reserved - rtx.quantity);
  }

  const actor = authUser
    ? { id: authUser.id, name: authUser.name, role: authUser.role }
    : { id: order.customerId, name: order.customerName, role: 'customer' as UserRole };

  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId: order.id,
    status: 'cancelled',
    note: reason ? `ألغى العميل الطلب — السبب: ${reason}` : 'ألغى العميل الطلب مباشرة من التطبيق.',
    updatedByUserId: actor.id,
    updatedByName: actor.name,
    createdAt: ts,
  });

  pushNotification(
    db,
    `order_cancelled_by_customer_${order.id}`,
    `إلغاء الطلب ${order.orderNumber} من العميل`,
    reason ? `قام ${actor.name} بإلغاء الطلب: ${reason}` : `قام ${actor.name} بإلغاء الطلب.`,
    { targetRole: 'admin', linkView: 'admin' },
  );

  recordAudit(
    db,
    actor,
    'CUSTOMER_CANCEL_ORDER',
    'Order',
    order.id,
    `إلغاء الطلب ${order.orderNumber} من العميل${reason ? ` (${reason})` : ''}`,
  );
  saveDb(db);

  res.json({
    order,
    statusLabel: ORDER_STATUS_LABELS[order.status],
    history: db.orderStatusHistory
      .filter((h) => h.orderId === order.id)
      .sort((a, b) => new Date(b.createdAt).getTime() - new Date(a.createdAt).getTime()),
  });
});

// Authenticated receipt viewing (ONLY customer owner or admin/sales)
app.get('/api/orders/:id/receipt', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const order = db.orders.find((o) => o.id === req.params.id);
  if (!order) {
    res.status(404).json({ error: 'الطلب غير موجود.' });
    return;
  }
  const isStaff = ['admin', 'sales'].includes(user.role);
  if (!isStaff && order.customerId !== user.id) {
    res.status(403).json({ error: 'ليس لديك صلاحية عرض هذا الإيصال.' });
    return;
  }
  const found = findReceiptFile(order.id);
  if (!found) {
    res.status(404).json({ error: 'لا يوجد إيصال مرفق لهذا الطلب.' });
    return;
  }
  res.setHeader('Content-Type', found.contentType);
  res.setHeader('Cache-Control', 'private, no-store');
  res.sendFile(found.filePath);
});

// Customer submits/updates transfer reference & receipt proof for Vodafone Cash / Bank Transfer
app.post('/api/orders/:id/payment-proof', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const order = db.orders.find((o) => o.id === req.params.id);
  if (!order) {
    res.status(404).json({ error: 'الطلب غير موجود.' });
    return;
  }
  if (order.customerId !== user.id) {
    res.status(403).json({ error: 'غير مصرح بتعديل بيانات دفع هذا الطلب.' });
    return;
  }
  if (!order.paymentMethod || order.paymentMethod === 'cod') {
    res.status(400).json({ error: 'هذا الطلب مسجل بطريقة الدفع عند الاستلام.' });
    return;
  }
  if (order.paymentStatus === 'verified') {
    res.status(409).json({ error: 'تم تأكيد دفع هذا الطلب مسبقاً.' });
    return;
  }

  const paymentReference = sanitizeText(req.body?.paymentReference, 120);
  const paymentSenderName = sanitizeText(req.body?.paymentSenderName, 120);
  const paymentProofDataUrl =
    typeof req.body?.paymentProofDataUrl === 'string' ? req.body.paymentProofDataUrl : '';

  if (!paymentReference && !paymentProofDataUrl) {
    res.status(400).json({ error: 'يرجى إدخال رقم العملية المرجعي أو إرفاق صورة الإيصال.' });
    return;
  }

  if (paymentProofDataUrl) {
    try {
      order.paymentProofUrl = saveReceiptForOrder(order.id, paymentProofDataUrl) || order.paymentProofUrl || '';
    } catch (err) {
      res.status(400).json({ error: err instanceof Error ? err.message : 'تعذر حفظ صورة الإيصال.' });
      return;
    }
  }
  if (paymentReference) order.paymentReference = paymentReference;
  if (paymentSenderName) order.paymentSenderName = paymentSenderName;
  order.paymentStatus = 'pending_verification';
  order.updatedAt = new Date().toISOString();

  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId: order.id,
    status: order.status,
    note: `تم إرسال بيانات التحويل (${PAYMENT_METHOD_LABELS[order.paymentMethod]}) — بانتظار مراجعة الإدارة.`,
    updatedByUserId: user.id,
    updatedByName: user.name,
    createdAt: order.updatedAt,
  });
  pushNotification(
    db,
    `payment_proof_${order.id}_${Date.now()}`,
    `إيصال تحويل للطلب ${order.orderNumber}`,
    `أرسل ${user.name} بيانات التحويل عبر ${PAYMENT_METHOD_LABELS[order.paymentMethod]}.`,
    { targetRole: 'admin', linkView: 'admin' },
  );
  recordAudit(db, user, 'SUBMIT_PAYMENT_PROOF', 'Order', order.id, `${order.orderNumber} (${order.paymentMethod})`);
  saveDb(db);
  res.json({ order });
});

// Admin/Sales verify or reject Vodafone Cash / Bank Transfer payment
app.patch('/api/orders/:id/payment', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const actor = req.authUser!;
  const order = db.orders.find((o) => o.id === req.params.id);
  if (!order) {
    res.status(404).json({ error: 'الطلب غير موجود.' });
    return;
  }
  const nextPaymentStatus = req.body?.paymentStatus as PaymentStatus;
  if (!['unpaid', 'pending_verification', 'verified', 'rejected'].includes(nextPaymentStatus)) {
    res.status(400).json({ error: 'حالة الدفع غير صالحة.' });
    return;
  }
  const paymentNote = sanitizeText(req.body?.paymentNote, 300);
  const ts = new Date().toISOString();
  order.paymentStatus = nextPaymentStatus;
  order.paymentNote = paymentNote;
  if (nextPaymentStatus === 'verified') {
    order.paymentVerifiedBy = actor.name;
    order.paymentVerifiedAt = ts;
  }
  order.updatedAt = ts;

  const statusText = PAYMENT_STATUS_LABELS[nextPaymentStatus];
  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId: order.id,
    status: order.status,
    note: paymentNote ? `تحديث الدفع: ${statusText} — ${paymentNote}` : `تحديث الدفع: ${statusText}`,
    updatedByUserId: actor.id,
    updatedByName: actor.name,
    createdAt: ts,
  });
  pushNotification(
    db,
    `payment_status_${order.id}_${nextPaymentStatus}_${Date.now()}`,
    `تحديث حالة الدفع للطلب ${order.orderNumber}`,
    paymentNote ? `${statusText} (${paymentNote})` : statusText,
    { userId: order.customerId, linkView: 'orders' },
  );
  recordAudit(db, actor, 'UPDATE_PAYMENT_STATUS', 'Order', order.id, `${order.orderNumber} -> ${nextPaymentStatus}`);
  saveDb(db);
  res.json({ order });
});

app.get('/api/orders', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  advanceAutomatedOrders(db);
  const user = req.authUser!;
  let list = db.orders;
  if (user.role === 'customer') {
    list = list.filter((o) => o.customerId === user.id);
  } else if (user.role === 'trader') {
    list = list.filter((o) => o.traderId === user.traderId || o.customerId === user.id);
  } else if (user.role === 'agent') {
    const agent = db.deliveryAgents.find((a) => a.userId === user.id);
    list = agent ? list.filter((o) => o.assignedAgentId === agent.id) : [];
  }

  const enriched = list.map((o) => {
    const base = {
      ...o,
      items: db.orderItems.filter((oi) => oi.orderId === o.id),
      history: db.orderStatusHistory
        .filter((h) => h.orderId === o.id)
        .sort((a, b) => new Date(b.createdAt).getTime() - new Date(a.createdAt).getTime()),
      agent: o.assignedAgentId ? db.deliveryAgents.find((a) => a.id === o.assignedAgentId) || null : null,
    };
    if (user.role === 'agent') {
      return {
        ...base,
        paymentReference: '',
        paymentSenderName: '',
        paymentProofUrl: '',
      };
    }
    return base;
  });
  res.json({ orders: enriched });
});

app.patch('/api/orders/:id/status', requireRoles('admin', 'sales', 'warehouse', 'agent'), (req: AuthedRequest, res) => {
  const db = getDb();
  const actor = req.authUser!;
  const order = db.orders.find((o) => o.id === req.params.id);
  if (!order) {
    res.status(404).json({ error: 'الطلب غير موجود.' });
    return;
  }

  if (actor.role === 'agent') {
    const agent = db.deliveryAgents.find((a) => a.userId === actor.id);
    if (!agent || order.assignedAgentId !== agent.id) {
      res.status(403).json({ error: 'هذا الطلب غير مسند إليك.' });
      return;
    }
  }

  const requestedStatus = req.body?.status as OrderStatus;
  if (!requestedStatus || !(requestedStatus in ORDER_STATUS_LABELS)) {
    res.status(400).json({ error: 'حالة الطلب غير صالحة.' });
    return;
  }
  let nextStatus: OrderStatus = requestedStatus;
  const ts = new Date().toISOString();

  if (req.body?.assignedAgentId !== undefined && ['admin', 'sales', 'warehouse'].includes(actor.role)) {
    order.assignedAgentId = sanitizeText(req.body.assignedAgentId, 80) || null;
    // Automatically move to out_for_delivery when an agent is assigned (unless admin explicitly set cancel/return/delivered/etc.)
    if (
      order.assignedAgentId &&
      !TERMINAL_OR_HOLD_STATUSES.includes(requestedStatus) &&
      ['received', 'reviewing', 'confirmed', 'preparing', 'ready'].includes(requestedStatus)
    ) {
      nextStatus = 'out_for_delivery';
    }
  }

  const note =
    sanitizeText(req.body?.note, 300) ||
    (nextStatus === 'out_for_delivery' && requestedStatus !== 'out_for_delivery'
      ? 'تم إسناد المندوب وتحويل الطلب تلقائياً إلى: خرج مع المندوب.'
      : `تحديث الحالة إلى ${ORDER_STATUS_LABELS[nextStatus]}`);

  order.status = nextStatus;
  order.updatedAt = ts;
  if ((nextStatus === 'out_for_delivery' || nextStatus === 'on_the_way') && !order.outForDeliveryAt) {
    order.outForDeliveryAt = ts;
    order.estimatedDeliveryAt = new Date(Date.parse(ts) + AUTO_DELIVERED_AFTER_OUT_MS).toISOString();
  }

  if (order.assignedAgentId && ['admin', 'sales', 'warehouse'].includes(actor.role)) {
    const existingDel = db.deliveries.find((d) => d.orderId === order.id);
    if (existingDel) {
      existingDel.agentId = order.assignedAgentId;
      existingDel.status = nextStatus;
      existingDel.updatedAt = ts;
    } else {
      db.deliveries.push({
        id: makeId('del'),
        orderId: order.id,
        agentId: order.assignedAgentId,
        status: nextStatus,
        notes: note,
        deliveredAt: null,
        updatedAt: ts,
      });
    }
  }

  // Optional admin price confirmation on review
  if (Array.isArray(req.body?.itemPrices) && ['admin', 'sales'].includes(actor.role)) {
    let subtotal = 0;
    for (const p of req.body.itemPrices) {
      const oi = db.orderItems.find((item) => item.id === p.orderItemId && item.orderId === order.id && !item.isGift);
      if (oi && typeof p.unitPrice === 'number' && p.unitPrice >= 0) {
        oi.unitPrice = p.unitPrice;
        oi.lineTotal = Number((p.unitPrice * oi.quantity).toFixed(2));
      }
    }
    const nonGifts = db.orderItems.filter((item) => item.orderId === order.id && !item.isGift);
    const anyMissing = nonGifts.some((i) => i.unitPrice === null);
    if (!anyMissing) {
      subtotal = nonGifts.reduce((sum, i) => sum + (i.lineTotal || 0), 0);
      order.subtotal = Number(subtotal.toFixed(2));
      order.total = Number(Math.max(0, order.subtotal - order.discountTotal).toFixed(2));
      order.pricingPending = false;
    }
  }

  // Deduct stock ONCE when confirmed / preparing / delivered
  if (
    ['confirmed', 'preparing', 'ready', 'out_for_delivery', 'on_the_way', 'delivered'].includes(nextStatus) &&
    !order.inventoryDeducted
  ) {
    const items = db.orderItems.filter((oi) => oi.orderId === order.id && !oi.isGift);
    for (const oi of items) {
      const inv = db.inventory.find((i) => i.productId === oi.productId);
      if (inv && inv.onHand >= oi.quantity) {
        inv.onHand -= oi.quantity;
        inv.reserved = Math.max(0, inv.reserved - oi.quantity);
        inv.updatedAt = ts;
        db.stockMovements.unshift({
          id: makeId('mov'),
          inventoryId: inv.id,
          productId: oi.productId,
          ownerType: inv.ownerType,
          traderId: inv.traderId,
          type: 'out',
          quantity: oi.quantity,
          referenceOrderId: order.id,
          note: `صرف مخزون للطلب ${order.orderNumber}`,
          createdBy: actor.name,
          createdAt: ts,
        });
      }
    }
    order.inventoryDeducted = true;
  }

  // Release reservations on cancel
  if (nextStatus === 'cancelled') {
    const items = db.orderItems.filter((oi) => oi.orderId === order.id && !oi.isGift);
    for (const oi of items) {
      const inv = db.inventory.find((i) => i.productId === oi.productId);
      if (inv && !order.inventoryDeducted) {
        inv.reserved = Math.max(0, inv.reserved - oi.quantity);
        inv.updatedAt = ts;
      }
    }
    for (const rtx of db.rewardTransactions.filter((r) => r.orderId === order.id && r.status === 'reserved')) {
      rtx.status = 'cancelled';
      const gInv = db.giftInventory.find((g) => g.rewardId === rtx.rewardId);
      if (gInv) gInv.reserved = Math.max(0, gInv.reserved - rtx.quantity);
    }
  }

  // Delivered: grant gifts, record delivery timestamp, calculate trader commission ONCE
  if (nextStatus === 'delivered') {
    const del = db.deliveries.find((d) => d.orderId === order.id);
    if (del) {
      del.status = 'delivered';
      del.deliveredAt = ts;
      del.updatedAt = ts;
    }
    for (const rtx of db.rewardTransactions.filter((r) => r.orderId === order.id && r.status === 'reserved')) {
      rtx.status = 'granted';
      const gInv = db.giftInventory.find((g) => g.rewardId === rtx.rewardId);
      if (gInv) {
        gInv.onHand = Math.max(0, gInv.onHand - rtx.quantity);
        gInv.reserved = Math.max(0, gInv.reserved - rtx.quantity);
      }
      const rule = db.rewardRules.find((rr) => rr.id === rtx.ruleId);
      if (rule) rule.grantedCount += 1;
    }
    if (order.traderId && !order.commissionCalculated && order.total !== null && order.total > 0) {
      const trader = db.traders.find((t) => t.id === order.traderId);
      if (trader) {
        const level = db.traderLevels.find((l) => l.id === trader.levelId);
        let commissionAmount = 0;
        let ruleType: 'percentage' | 'fixed' = 'percentage';
        let rateOrAmount = 0;
        if (trader.fixedCommission && trader.fixedCommission > 0) {
          ruleType = 'fixed';
          rateOrAmount = trader.fixedCommission;
          commissionAmount = trader.fixedCommission;
        } else {
          const rate = trader.customCommissionRate ?? level?.commissionRatePercent ?? 0;
          rateOrAmount = rate;
          commissionAmount = Number(((order.total * rate) / 100).toFixed(2));
        }

        db.commissions.unshift({
          id: makeId('com'),
          orderId: order.id,
          orderNumber: order.orderNumber,
          traderId: trader.id,
          levelId: trader.levelId,
          ruleType,
          rateOrAmount,
          eligibleSales: order.total,
          commissionAmount,
          status: 'eligible',
          createdAt: ts,
        });
        // Immutable ledger entries
        db.financialTransactions.unshift({
          id: makeId('ftx'),
          traderId: trader.id,
          orderId: order.id,
          type: 'sale',
          direction: 'credit',
          amount: order.total,
          reason: `مبيعات مكتملة للطلب ${order.orderNumber}`,
          referenceId: order.id,
          createdByUserId: actor.id,
          createdByName: actor.name,
          createdAt: ts,
        });
        if (commissionAmount > 0) {
          db.financialTransactions.unshift({
            id: makeId('ftx'),
            traderId: trader.id,
            orderId: order.id,
            type: 'commission',
            direction: 'debit',
            amount: commissionAmount,
            reason: `عمولة منصة كساب للطلب ${order.orderNumber}`,
            referenceId: order.id,
            createdByUserId: actor.id,
            createdByName: actor.name,
            createdAt: ts,
          });
        }
        const monthKey = ts.slice(0, 7);
        let salesRec = db.traderSales.find((s) => s.traderId === trader.id && s.monthKey === monthKey);
        if (!salesRec) {
          salesRec = {
            id: makeId('tsl'),
            traderId: trader.id,
            monthKey,
            totalSales: 0,
            completedOrders: 0,
            totalCommission: 0,
            rewardStatus: 'قيد التقدم',
          };
          db.traderSales.push(salesRec);
        }
        salesRec.totalSales = Number((salesRec.totalSales + order.total).toFixed(2));
        salesRec.completedOrders += 1;
        salesRec.totalCommission = Number((salesRec.totalCommission + commissionAmount).toFixed(2));
        order.commissionCalculated = true;
      }
    }
  }

  // Handle return reversal via immutable adjustment entry
  if (nextStatus === 'returned' && order.commissionCalculated && order.traderId) {
    const com = db.commissions.find((c) => c.orderId === order.id && c.status !== 'reversed');
    if (com) {
      com.status = 'reversed';
      db.financialTransactions.unshift({
        id: makeId('ftx'),
        traderId: order.traderId,
        orderId: order.id,
        type: 'return',
        direction: 'debit',
        amount: com.eligibleSales,
        reason: `تسوية مرتجع للطلب ${order.orderNumber}`,
        referenceId: com.id,
        createdByUserId: actor.id,
        createdByName: actor.name,
        createdAt: ts,
      });
      if (com.commissionAmount > 0) {
        db.financialTransactions.unshift({
          id: makeId('ftx'),
          traderId: order.traderId,
          orderId: order.id,
          type: 'adjustment',
          direction: 'credit',
          amount: com.commissionAmount,
          reason: `رد عمولة بسبب مرتجع الطلب ${order.orderNumber}`,
          referenceId: com.id,
          createdByUserId: actor.id,
          createdByName: actor.name,
          createdAt: ts,
        });
      }
    }
  }

  db.orderStatusHistory.unshift({
    id: makeId('hist'),
    orderId: order.id,
    status: nextStatus,
    note,
    updatedByUserId: actor.id,
    updatedByName: actor.name,
    createdAt: ts,
  });

  pushNotification(
    db,
    `order_status_${order.id}_${nextStatus}_${Date.now()}`,
    `تحديث الطلب ${order.orderNumber}`,
    `أصبحت حالة طلبك: ${ORDER_STATUS_LABELS[nextStatus]}`,
    { userId: order.customerId, linkView: 'orders' },
  );

  recordAudit(db, actor, 'UPDATE_ORDER_STATUS', 'Order', order.id, `${order.orderNumber} -> ${nextStatus}`);
  saveDb(db);
  res.json({ order });
});

// ---------- PARTNERS / TRADERS ----------
app.post('/api/partners/apply', (req: AuthedRequest, res) => {
  const db = getDb();
  const businessName = sanitizeText(req.body?.businessName, 140);
  const ownerName = sanitizeText(req.body?.ownerName, 120);
  const managerName = sanitizeText(req.body?.managerName, 120) || ownerName;
  const phone = sanitizeText(req.body?.phone, 30);
  const whatsapp = sanitizeText(req.body?.whatsapp, 30) || phone;
  const email = sanitizeText(req.body?.email, 160).toLowerCase();
  const governorate = sanitizeText(req.body?.governorate, 80);
  const city = sanitizeText(req.body?.city, 80);
  const address = sanitizeText(req.body?.address, 260);
  const activityType = sanitizeText(req.body?.activityType, 120) || 'تجارة مواد غذائية';
  const documentsNote = sanitizeText(req.body?.documentsNote, 400);
  const mapsUrl = sanitizeUrl(req.body?.mapsUrl);
  const modelType: 'kassab_only' | 'hybrid_approved' =
    req.body?.modelType === 'hybrid_approved' ? 'hybrid_approved' : 'kassab_only';
  const password = typeof req.body?.password === 'string' ? req.body.password : '';

  if (!businessName || !ownerName || !phone || !email || !governorate || !address) {
    res.status(400).json({ error: 'يرجى استيفاء جميع البيانات الأساسية لنموذج الانضمام.' });
    return;
  }

  let user = req.authUser;
  const ts = new Date().toISOString();

  if (!user) {
    if (password.length < 6) {
      res.status(400).json({ error: 'يرجى إدخال كلمة مرور لا تقل عن 6 أحرف لحساب الشريك.' });
      return;
    }
    if (db.users.some((u) => u.email.toLowerCase() === email)) {
      res.status(409).json({ error: 'البريد الإلكتروني مسجل بالفعل. يرجى تسجيل الدخول أولاً.' });
      return;
    }
    const { hash, salt } = hashPassword(password);
    user = {
      id: makeId('usr'),
      name: ownerName,
      email,
      phone,
      whatsapp,
      role: 'trader',
      customerType: 'distributor',
      governorate,
      city,
      address,
      addresses: [{ id: makeId('addr'), label: businessName, governorate, city, address, mapsUrl }],
      status: 'pending',
      createdAt: ts,
      passwordHash: hash,
      passwordSalt: salt,
    };
    db.users.push(user);
  }

  const traderId = makeId('trd');
  const storeId = makeId('str');
  const slug = `store-${traderId.slice(-6)}`;

  const trader = {
    id: traderId,
    userId: user.id,
    businessName,
    ownerName,
    managerName,
    phone,
    whatsapp,
    email,
    governorate,
    city,
    address,
    activityType,
    documentsNote,
    mapsUrl,
    geoLat: null,
    geoLng: null,
    levelId: 'lvl_approved',
    modelType,
    customCommissionRate: null,
    fixedCommission: null,
    status: 'pending' as const,
    createdAt: ts,
  };
  db.traders.unshift(trader);

  const store = {
    id: storeId,
    traderId,
    name: businessName,
    slug,
    description: `متجر ${businessName} داخل شبكة تجار كساب`,
    logoUrl: '',
    coverUrl: '',
    active: false, // Activated once admin approves!
    createdAt: ts,
  };
  db.partnerStores.unshift(store);

  user.traderId = traderId;
  user.storeId = storeId;
  user.role = user.role === 'admin' ? 'admin' : 'trader';

  pushNotification(db, `partner_apply_${traderId}`, 'طلب انضمام تاجر جديد', `النشاط التجاري: ${businessName}`, {
    targetRole: 'admin',
    linkView: 'admin',
  });
  recordAudit(db, user, 'APPLY_PARTNER', 'Trader', traderId, `تقديم طلب انضمام لشبكة كساب: ${businessName}`);
  saveDb(db);

  res.status(201).json({
    message: 'تم إرسال طلب الانضمام بنجاح. الحساب حالياً بانتظار موافقة الإدارة.',
    trader,
    store,
  });
});

// Trader self dashboard (isolated — NEVER exposes other traders!)
app.get('/api/trader/dashboard', requireRoles('trader', 'admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const traderId = user.role === 'admin' && typeof req.query.traderId === 'string'
    ? req.query.traderId
    : user.traderId;
  if (!traderId) {
    res.status(404).json({ error: 'لا يوجد حساب تاجر مرتبط بهذا المستخدم.' });
    return;
  }
  const trader = db.traders.find((t) => t.id === traderId);
  if (!trader) {
    res.status(404).json({ error: 'التاجر غير موجود.' });
    return;
  }
  const store = db.partnerStores.find((s) => s.traderId === trader.id) || null;
  const level = db.traderLevels.find((l) => l.id === trader.levelId) || null;
  const products = enrichProducts(db.products.filter((p) => p.traderId === trader.id));
  const orders = db.orders.filter((o) => o.traderId === trader.id);
  const commissions = db.commissions.filter((c) => c.traderId === trader.id);
  const transactions = db.financialTransactions.filter((f) => f.traderId === trader.id);
  const settlements = db.settlements.filter((s) => s.traderId === trader.id);
  const supplierRequests = db.supplierRequests.filter((r) => r.traderId === trader.id);
  const sales = db.traderSales.filter((s) => s.traderId === trader.id);

  const totalSales = transactions.filter((t) => t.type === 'sale').reduce((s, t) => s + t.amount, 0);
  const totalCommission = transactions.filter((t) => t.type === 'commission').reduce((s, t) => s + t.amount, 0);
  const totalPayouts = transactions.filter((t) => t.type === 'payout').reduce((s, t) => s + t.amount, 0);
  const totalReturns = transactions.filter((t) => t.type === 'return').reduce((s, t) => s + t.amount, 0);
  const totalAdjustments = transactions
    .filter((t) => t.type === 'adjustment')
    .reduce((s, t) => s + (t.direction === 'credit' ? t.amount : -t.amount), 0);
  const netBalance = Number((totalSales - totalCommission - totalPayouts - totalReturns + totalAdjustments).toFixed(2));

  res.json({
    trader,
    store,
    level,
    products,
    orders,
    commissions,
    transactions,
    settlements,
    supplierRequests,
    sales,
    summary: { totalSales, totalCommission, totalPayouts, totalReturns, totalAdjustments, netBalance },
  });
});

app.patch('/api/trader/store', requireRoles('trader'), (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const store = db.partnerStores.find((s) => s.traderId === user.traderId);
  if (!store) {
    res.status(404).json({ error: 'المتجر غير موجود.' });
    return;
  }
  if (req.body?.name) store.name = sanitizeText(req.body.name, 140);
  if (req.body?.description !== undefined) store.description = sanitizeText(req.body.description, 400);
  if (req.body?.logoUrl !== undefined) store.logoUrl = sanitizeUrl(req.body.logoUrl);
  if (req.body?.coverUrl !== undefined) store.coverUrl = sanitizeUrl(req.body.coverUrl);
  saveDb(db);
  res.json({ store });
});

app.post('/api/trader/supplier-requests', requireRoles('trader'), (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const itemsSummary = sanitizeText(req.body?.itemsSummary, 400);
  const note = sanitizeText(req.body?.note, 400);
  if (!user.traderId || !user.storeId || !itemsSummary) {
    res.status(400).json({ error: 'يرجى تحديد تفاصيل طلب إعادة التوريد.' });
    return;
  }
  const reqRecord = {
    id: makeId('sup'),
    traderId: user.traderId,
    storeId: user.storeId,
    itemsSummary,
    requestedProducts: Array.isArray(req.body?.requestedProducts) ? req.body.requestedProducts : [],
    note,
    status: 'pending' as const,
    createdAt: new Date().toISOString(),
  };
  db.supplierRequests.unshift(reqRecord);
  pushNotification(db, `sup_${reqRecord.id}`, 'طلب إعادة توريد من تاجر', itemsSummary, {
    targetRole: 'admin',
    linkView: 'admin',
  });
  saveDb(db);
  res.status(201).json({ request: reqRecord });
});

app.post('/api/trader/products', requireRoles('trader'), (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const trader = db.traders.find((t) => t.id === user.traderId);
  if (!trader || trader.status !== 'approved') {
    res.status(403).json({ error: 'يجب اعتماد حساب التاجر أولاً.' });
    return;
  }
  if (trader.modelType !== 'hybrid_approved') {
    res.status(403).json({ error: 'حسابك مخصص لبيع منتجات كساب فقط. تواصل مع الإدارة لتفعيل إضافة منتجاتك الخاصة.' });
    return;
  }
  const name = sanitizeText(req.body?.name, 140);
  const categoryId = sanitizeText(req.body?.categoryId, 80);
  if (!name || !db.categories.some((c) => c.id === categoryId)) {
    res.status(400).json({ error: 'أدخل اسم المنتج والقسم بشكل صحيح.' });
    return;
  }
  const ts = new Date().toISOString();
  const product: Product = {
    id: makeId('prd'),
    name,
    categoryId,
    subCategoryId: null,
    brandId: null,
    sourceType: 'trader',
    traderId: trader.id,
    storeId: user.storeId || null,
    weightOrSize: sanitizeText(req.body?.weightOrSize, 80) || 'حسب العبوة',
    saleUnit: sanitizeText(req.body?.saleUnit, 60) || 'وحدة',
    retailPrice: typeof req.body?.retailPrice === 'number' ? req.body.retailPrice : null,
    wholesalePrice: typeof req.body?.wholesalePrice === 'number' ? req.body.wholesalePrice : null,
    cartonPrice: null,
    unitsPerCarton: null,
    description: sanitizeText(req.body?.description, 500),
    availability: 'on_request',
    isBestSeller: false,
    isNew: true,
    approvalStatus: 'pending', // Requires admin approval!
    active: true,
    createdAt: ts,
    updatedAt: ts,
  };
  db.products.unshift(product);
  db.inventory.push({
    id: makeId('inv'),
    ownerType: 'trader',
    traderId: trader.id,
    productId: product.id,
    onHand: Math.max(0, Number(req.body?.initialStock) || 0),
    reserved: 0,
    reorderLevel: 5,
    updatedAt: ts,
  });
  recordAudit(db, user, 'TRADER_ADD_PRODUCT', 'Product', product.id, `إضافة منتج تاجر بانتظار موافقة الإدارة: ${name}`);
  saveDb(db);
  res.status(201).json({ product });
});

// ---------- COMPLAINTS & SUPPORT ----------
app.get('/api/complaints', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const list = ['admin', 'support', 'sales'].includes(user.role)
    ? db.complaints
    : db.complaints.filter((c) => c.customerId === user.id);
  const enriched = list.map((c) => ({
    ...c,
    messages: db.messages.filter((m) => m.complaintId === c.id),
  }));
  res.json({ complaints: enriched });
});

app.post('/api/complaints', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const description = sanitizeText(req.body?.description, 1000);
  if (!description) {
    res.status(400).json({ error: 'يرجى كتابة تفاصيل الشكوى أو الطلب.' });
    return;
  }
  const category = ['missing_item', 'damaged', 'delay', 'modify_order', 'cancel_order', 'general'].includes(req.body?.category)
    ? req.body.category
    : 'general';
  const orderNumber = sanitizeText(req.body?.orderNumber, 40);
  const matchedOrder = orderNumber ? db.orders.find((o) => o.orderNumber.toUpperCase() === orderNumber.toUpperCase()) : null;
  const ts = new Date().toISOString();
  const id = makeId('cmp');
  const ticketNumber = `TKT-${String(db.complaints.length + 1).padStart(4, '0')}`;
  const complaint = {
    id,
    ticketNumber,
    customerId: user.id,
    customerName: user.name,
    customerPhone: user.phone,
    orderId: matchedOrder?.id || null,
    orderNumber: matchedOrder?.orderNumber || (orderNumber || null),
    category,
    description,
    attachmentUrls: Array.isArray(req.body?.attachmentUrls)
      ? req.body.attachmentUrls.map((u: unknown) => sanitizeUrl(u)).filter(Boolean).slice(0, 5)
      : [],
    status: 'open' as const,
    createdAt: ts,
    updatedAt: ts,
  };
  db.complaints.unshift(complaint);
  pushNotification(db, `cmp_${id}`, 'شكوى جديدة مسجلة', `رقم المتابعة: ${ticketNumber}`, {
    targetRole: 'support',
    linkView: 'admin',
  });
  saveDb(db);
  res.status(201).json({ complaint });
});

app.post('/api/complaints/:id/messages', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const complaint = db.complaints.find((c) => c.id === req.params.id);
  if (!complaint) {
    res.status(404).json({ error: 'الشكوى غير موجودة.' });
    return;
  }
  if (!['admin', 'support', 'sales'].includes(user.role) && complaint.customerId !== user.id) {
    res.status(403).json({ error: 'غير مصرح بالرد على هذه الشكوى.' });
    return;
  }
  const body = sanitizeText(req.body?.body, 1000);
  if (!body) {
    res.status(400).json({ error: 'أدخل نص الرسالة.' });
    return;
  }
  const ts = new Date().toISOString();
  const msg = {
    id: makeId('msg'),
    complaintId: complaint.id,
    senderId: user.id,
    senderName: user.name,
    senderRole: user.role,
    body,
    createdAt: ts,
  };
  db.messages.push(msg);
  complaint.updatedAt = ts;
  if (req.body?.status && ['admin', 'support'].includes(user.role)) {
    complaint.status = req.body.status;
  }
  pushNotification(
    db,
    `cmp_reply_${msg.id}`,
    `رد على الشكوى ${complaint.ticketNumber}`,
    body.slice(0, 120),
    { userId: complaint.customerId, linkView: 'support' },
  );
  saveDb(db);
  res.status(201).json({ message: msg });
});

// ---------- REVIEWS ----------
app.get('/api/products/:id/reviews', (req, res) => {
  const db = getDb();
  res.json({ reviews: db.reviews.filter((r) => r.productId === req.params.id) });
});

app.post('/api/products/:id/reviews', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const rating = Math.min(5, Math.max(1, Number(req.body?.rating) || 5));
  const comment = sanitizeText(req.body?.comment, 500);
  if (!comment) {
    res.status(400).json({ error: 'أدخل نص التقييم.' });
    return;
  }
  const review = {
    id: makeId('rev'),
    productId: req.params.id,
    customerId: req.authUser!.id,
    customerName: req.authUser!.name,
    rating,
    comment,
    createdAt: new Date().toISOString(),
  };
  db.reviews.unshift(review);
  saveDb(db);
  res.status(201).json({ review });
});

// ---------- NOTIFICATIONS ----------
app.get('/api/notifications', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const user = req.authUser!;
  const items = db.notifications
    .filter((n) => n.userId === user.id || n.targetRole === user.role || n.targetRole === 'all')
    .slice(0, 50)
    .map((n) => ({ ...n, isRead: n.readBy.includes(user.id) }));
  res.json({ notifications: items });
});

app.post('/api/notifications/:id/read', requireAuth, (req: AuthedRequest, res) => {
  const db = getDb();
  const n = db.notifications.find((item) => item.id === req.params.id);
  if (n && !n.readBy.includes(req.authUser!.id)) {
    n.readBy.push(req.authUser!.id);
    saveDb(db);
  }
  res.json({ ok: true });
});

// ---------- ADMIN DASHBOARD OVERVIEW & CRUD ----------
app.get('/api/admin/overview', requireRoles('admin', 'sales', 'warehouse', 'support'), (req: AuthedRequest, res) => {
  const db = getDb();
  advanceAutomatedOrders(db);
  const orders = db.orders;
  const completedOrders = orders.filter((o) => o.status === 'delivered');
  const todayStr = new Date().toISOString().slice(0, 10);

  const kpis = {
    totalOrders: orders.length,
    newOrders: orders.filter((o) => o.status === 'received').length,
    reviewingOrders: orders.filter((o) => o.status === 'reviewing').length,
    completedOrders: completedOrders.length,
    cancelledOrders: orders.filter((o) => o.status === 'cancelled').length,
    dailySales: completedOrders
      .filter((o) => o.updatedAt.slice(0, 10) === todayStr)
      .reduce((s, o) => s + (o.total || 0), 0),
    wholesaleSales: completedOrders
      .filter((o) => o.orderType === 'wholesale')
      .reduce((s, o) => s + (o.total || 0), 0),
    retailSales: completedOrders
      .filter((o) => o.orderType === 'retail')
      .reduce((s, o) => s + (o.total || 0), 0),
    customersCount: db.users.filter((u) => u.role === 'customer').length,
    tradersCount: db.traders.filter((t) => t.status === 'approved').length,
    pendingTradersCount: db.traders.filter((t) => t.status === 'pending').length,
    productsCount: db.products.length,
    lowStockCount: db.inventory.filter((i) => i.onHand <= i.reorderLevel).length,
    activeOffersCount: db.offers.filter((o) => o.status === 'active').length,
    giftsReservedCount: db.rewardTransactions.filter((r) => r.status === 'reserved').length,
    giftsGrantedCount: db.rewardTransactions.filter((r) => r.status === 'granted').length,
    totalCommissions: db.commissions.filter((c) => c.status !== 'reversed').reduce((s, c) => s + c.commissionAmount, 0),
    openComplaintsCount: db.complaints.filter((c) => c.status === 'open' || c.status === 'in_progress').length,
  };

  res.json({
    kpis,
    categories: db.categories,
    brands: db.brands,
    products: enrichProducts(db.products),
    inventory: db.inventory,
    stockMovements: db.stockMovements.slice(0, 120),
    users: db.users.map(toPublicUser),
    traders: db.traders,
    partnerStores: db.partnerStores,
    traderLevels: db.traderLevels,
    deliveryAgents: db.deliveryAgents,
    deliveries: db.deliveries,
    orders: db.orders.map((o) => ({
      ...o,
      items: db.orderItems.filter((oi) => oi.orderId === o.id),
      history: db.orderStatusHistory.filter((h) => h.orderId === o.id),
    })),
    commissions: db.commissions,
    financialTransactions: req.authUser!.role === 'admin' ? db.financialTransactions : [],
    settlements: req.authUser!.role === 'admin' ? db.settlements : [],
    supplierRequests: db.supplierRequests,
    offers: db.offers,
    offerProducts: db.offerProducts,
    discountRules: db.discountRules,
    coupons: db.coupons,
    rewards: db.rewards,
    rewardRules: db.rewardRules,
    rewardTransactions: db.rewardTransactions,
    giftInventory: db.giftInventory,
    complaints: db.complaints.map((c) => ({
      ...c,
      messages: db.messages.filter((m) => m.complaintId === c.id),
    })),
    auditLogs: req.authUser!.role === 'admin' ? db.auditLogs.slice(0, 150) : [],
    paymentSettings: db.companySettings.paymentSettings || { ...DEFAULT_PAYMENT_SETTINGS },
    deliveryZones: db.deliveryZones || [],
    companySettings: {
      name: db.companySettings.name,
      arabicName: db.companySettings.arabicName,
      tagline: db.companySettings.tagline,
      address: db.companySettings.address,
      phone: db.companySettings.phone,
      googleMapsUrl: db.companySettings.googleMapsUrl,
      website: db.companySettings.website,
      solitaireYoutube: db.companySettings.solitaireYoutube,
      facebookPages: db.companySettings.facebookPages || DEFAULT_FACEBOOK_PAGES,
      wholesaleZones: db.companySettings.wholesaleZones,
      retailZone: db.companySettings.retailZone,
      about: db.companySettings.about || DEFAULT_COMPANY_EXTRA.about,
      vision: db.companySettings.vision || DEFAULT_COMPANY_EXTRA.vision,
      mission: db.companySettings.mission || DEFAULT_COMPANY_EXTRA.mission,
      goals: db.companySettings.goals || DEFAULT_COMPANY_EXTRA.goals,
      workingHours: db.companySettings.workingHours || DEFAULT_COMPANY_EXTRA.workingHours,
      privacyPolicy: db.companySettings.privacyPolicy || DEFAULT_COMPANY_EXTRA.privacyPolicy,
      termsPolicy: db.companySettings.termsPolicy || DEFAULT_COMPANY_EXTRA.termsPolicy,
      returnPolicy: db.companySettings.returnPolicy || DEFAULT_COMPANY_EXTRA.returnPolicy,
    },
  });
});

// Categories CRUD
app.post('/api/admin/categories', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 100);
  if (!name) {
    res.status(400).json({ error: 'أدخل اسم القسم.' });
    return;
  }
  const cat = {
    id: makeId('cat'),
    name,
    parentId: sanitizeText(req.body?.parentId, 80) || null,
    description: sanitizeText(req.body?.description, 300),
    sortOrder: db.categories.length + 1,
    active: true,
  };
  db.categories.push(cat);
  recordAudit(db, req.authUser!, 'CREATE_CATEGORY', 'Category', cat.id, name);
  saveDb(db);
  res.status(201).json({ category: cat });
});

app.delete('/api/admin/categories/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const cat = db.categories.find((c) => c.id === req.params.id);
  if (!cat) {
    res.status(404).json({ error: 'القسم غير موجود.' });
    return;
  }
  cat.active = false;
  recordAudit(db, req.authUser!, 'DISABLE_CATEGORY', 'Category', cat.id, cat.name);
  saveDb(db);
  res.json({ ok: true });
});

// Products CRUD & Pricing
app.post('/api/admin/products', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 160);
  const categoryId = sanitizeText(req.body?.categoryId, 80);
  if (!name || !categoryId) {
    res.status(400).json({ error: 'أدخل اسم المنتج والقسم.' });
    return;
  }
  const ts = new Date().toISOString();
  const parsePrice = (v: unknown): number | null => {
    if (v === null || v === undefined || v === '') return null;
    const n = Number(v);
    return Number.isFinite(n) && n >= 0 ? n : null;
  };
  const product: Product = {
    id: makeId('prd'),
    name,
    categoryId,
    subCategoryId: sanitizeText(req.body?.subCategoryId, 80) || null,
    brandId: sanitizeText(req.body?.brandId, 80) || 'brand_kassab',
    sourceType: 'kassab',
    traderId: null,
    storeId: null,
    weightOrSize: sanitizeText(req.body?.weightOrSize, 80) || 'حسب العبوة',
    saleUnit: sanitizeText(req.body?.saleUnit, 60) || 'وحدة',
    retailPrice: parsePrice(req.body?.retailPrice),
    wholesalePrice: parsePrice(req.body?.wholesalePrice),
    cartonPrice: parsePrice(req.body?.cartonPrice),
    unitsPerCarton: parsePrice(req.body?.unitsPerCarton),
    description: sanitizeText(req.body?.description, 600),
    availability: ['available', 'low_stock', 'out_of_stock', 'on_request'].includes(req.body?.availability)
      ? req.body.availability
      : 'on_request',
    isBestSeller: Boolean(req.body?.isBestSeller),
    isNew: Boolean(req.body?.isNew),
    approvalStatus: 'approved',
    active: true,
    createdAt: ts,
    updatedAt: ts,
  };
  db.products.unshift(product);
  const onHand = Math.max(0, Number(req.body?.onHand) || 0);
  db.inventory.push({
    id: makeId('inv'),
    ownerType: 'company',
    traderId: null,
    productId: product.id,
    onHand,
    reserved: 0,
    reorderLevel: Math.max(0, Number(req.body?.reorderLevel) || 10),
    updatedAt: ts,
  });
  recordAudit(db, req.authUser!, 'CREATE_PRODUCT', 'Product', product.id, name);
  saveDb(db);
  res.status(201).json({ product: enrichProducts([product])[0] });
});

app.patch('/api/admin/products/:id', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const product = db.products.find((p) => p.id === req.params.id);
  if (!product) {
    res.status(404).json({ error: 'المنتج غير موجود.' });
    return;
  }
  const parsePrice = (v: unknown): number | null => {
    if (v === null || v === undefined || v === '') return null;
    const n = Number(v);
    return Number.isFinite(n) && n >= 0 ? n : null;
  };
  if (req.body?.name !== undefined) product.name = sanitizeText(req.body.name, 160);
  if (req.body?.categoryId !== undefined) product.categoryId = sanitizeText(req.body.categoryId, 80);
  if (req.body?.weightOrSize !== undefined) product.weightOrSize = sanitizeText(req.body.weightOrSize, 80);
  if (req.body?.saleUnit !== undefined) product.saleUnit = sanitizeText(req.body.saleUnit, 60);
  if (req.body?.description !== undefined) product.description = sanitizeText(req.body.description, 600);
  if ('retailPrice' in (req.body || {})) product.retailPrice = parsePrice(req.body.retailPrice);
  if ('wholesalePrice' in (req.body || {})) product.wholesalePrice = parsePrice(req.body.wholesalePrice);
  if ('cartonPrice' in (req.body || {})) product.cartonPrice = parsePrice(req.body.cartonPrice);
  if ('unitsPerCarton' in (req.body || {})) product.unitsPerCarton = parsePrice(req.body.unitsPerCarton);
  if (req.body?.availability) product.availability = req.body.availability;
  if (req.body?.approvalStatus && req.authUser!.role === 'admin') product.approvalStatus = req.body.approvalStatus;
  if (typeof req.body?.isBestSeller === 'boolean') product.isBestSeller = req.body.isBestSeller;
  if (typeof req.body?.isNew === 'boolean') product.isNew = req.body.isNew;
  if (typeof req.body?.active === 'boolean') product.active = req.body.active;
  product.updatedAt = new Date().toISOString();

  recordAudit(db, req.authUser!, 'UPDATE_PRODUCT', 'Product', product.id, `تحديث ${product.name}`);
  saveDb(db);
  res.json({ product: enrichProducts([product])[0] });
});

// Product Images Manager (Real Phone/File Upload + Reorder + Primary + Delete)
app.post('/api/admin/products/:id/images', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const product = db.products.find((p) => p.id === req.params.id);
  if (!product) {
    res.status(404).json({ error: 'المنتج غير موجود.' });
    return;
  }

  let imageUrl = '';
  const dataUrl = typeof req.body?.dataUrl === 'string' ? req.body.dataUrl : '';
  const externalUrl = typeof req.body?.url === 'string' ? req.body.url : '';
  const isIllustrative = Boolean(req.body?.isIllustrative);
  const setPrimary = Boolean(req.body?.isPrimary);

  if (dataUrl) {
    const match = /^data:image\/(png|jpeg|jpg|webp);base64,([A-Za-z0-9+/=]+)$/.exec(dataUrl);
    if (!match) {
      res.status(400).json({ error: 'صيغة الصورة غير مدعومة (PNG / JPG / WEBP فقط).' });
      return;
    }
    const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
    const buffer = Buffer.from(match[2], 'base64');
    if (buffer.length > 5 * 1024 * 1024) {
      res.status(400).json({ error: 'حجم الصورة يجب ألا يتجاوز 5 ميجابايت.' });
      return;
    }
    const filename = `${makeId('img')}.${ext}`;
    const targetPath = path.resolve(UPLOADS_DIR, filename);
    if (!targetPath.startsWith(UPLOADS_DIR + path.sep)) {
      res.status(400).json({ error: 'مسار غير صالح.' });
      return;
    }
    fs.writeFileSync(targetPath, buffer);
    imageUrl = `/uploads/${filename}`;
  } else if (externalUrl) {
    imageUrl = sanitizeUrl(externalUrl);
    if (!imageUrl) {
      res.status(400).json({ error: 'رابط الصورة غير صالح.' });
      return;
    }
  } else {
    res.status(400).json({ error: 'يرجى اختيار صورة للرفع.' });
    return;
  }

  if (setPrimary) {
    for (const img of db.productImages.filter((i) => i.productId === product.id)) {
      img.isPrimary = false;
    }
  }

  const count = db.productImages.filter((i) => i.productId === product.id).length;
  const imgRecord = {
    id: makeId('pimg'),
    productId: product.id,
    url: imageUrl,
    isPrimary: setPrimary || count === 0,
    isIllustrative,
    sortOrder: count + 1,
    alt: sanitizeText(req.body?.alt, 160) || product.name,
    uploadedBy: req.authUser!.name,
    uploadedAt: new Date().toISOString(),
  };
  db.productImages.push(imgRecord);
  recordAudit(db, req.authUser!, 'UPLOAD_PRODUCT_IMAGE', 'ProductImage', imgRecord.id, `${product.name} (${isIllustrative ? 'توضيحية' : 'أصلية'})`);
  saveDb(db);
  res.status(201).json({ image: imgRecord });
});

app.patch('/api/admin/images/:imageId', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const img = db.productImages.find((i) => i.id === req.params.imageId);
  if (!img) {
    res.status(404).json({ error: 'الصورة غير موجودة.' });
    return;
  }
  if (req.body?.isPrimary === true) {
    for (const other of db.productImages.filter((i) => i.productId === img.productId)) {
      other.isPrimary = false;
    }
    img.isPrimary = true;
  }
  if (typeof req.body?.isIllustrative === 'boolean') img.isIllustrative = req.body.isIllustrative;
  if (typeof req.body?.sortOrder === 'number') img.sortOrder = req.body.sortOrder;
  saveDb(db);
  res.json({ image: img });
});

app.delete('/api/admin/images/:imageId', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const idx = db.productImages.findIndex((i) => i.id === req.params.imageId);
  if (idx === -1) {
    res.status(404).json({ error: 'الصورة غير موجودة.' });
    return;
  }
  const [removed] = db.productImages.splice(idx, 1);
  if (removed.isPrimary) {
    const next = db.productImages.find((i) => i.productId === removed.productId);
    if (next) next.isPrimary = true;
  }
  recordAudit(db, req.authUser!, 'DELETE_PRODUCT_IMAGE', 'ProductImage', removed.id, removed.productId);
  saveDb(db);
  res.json({ ok: true });
});

// Inventory Movements
app.post('/api/admin/inventory/adjust', requireRoles('admin', 'warehouse'), (req: AuthedRequest, res) => {
  const db = getDb();
  const productId = sanitizeText(req.body?.productId, 80);
  const type = req.body?.type;
  const qty = Math.floor(Number(req.body?.quantity) || 0);
  const note = sanitizeText(req.body?.note, 300) || 'تعديل مخزون يدوي';

  if (!productId || qty <= 0 || !['in', 'out', 'adjustment'].includes(type)) {
    res.status(400).json({ error: 'بيانات حركة المخزون غير صالحة.' });
    return;
  }

  let inv = db.inventory.find((i) => i.productId === productId);
  const ts = new Date().toISOString();
  if (!inv) {
    inv = {
      id: makeId('inv'),
      ownerType: 'company',
      traderId: null,
      productId,
      onHand: 0,
      reserved: 0,
      reorderLevel: 10,
      updatedAt: ts,
    };
    db.inventory.push(inv);
  }
  if (type === 'in') inv.onHand += qty;
  if (type === 'out') inv.onHand = Math.max(inv.reserved, inv.onHand - qty);
  if (type === 'adjustment') inv.onHand = qty;
  if (typeof req.body?.reorderLevel === 'number') inv.reorderLevel = Math.max(0, req.body.reorderLevel);
  inv.updatedAt = ts;

  const prod = db.products.find((p) => p.id === productId);
  if (prod) {
    if (inv.onHand - inv.reserved <= 0) prod.availability = 'out_of_stock';
    else if (inv.onHand - inv.reserved <= inv.reorderLevel) prod.availability = 'low_stock';
    else prod.availability = 'available';
  }

  db.stockMovements.unshift({
    id: makeId('mov'),
    inventoryId: inv.id,
    productId,
    ownerType: inv.ownerType,
    traderId: inv.traderId,
    type,
    quantity: qty,
    referenceOrderId: null,
    note,
    createdBy: req.authUser!.name,
    createdAt: ts,
  });

  recordAudit(db, req.authUser!, 'ADJUST_INVENTORY', 'Inventory', inv.id, `${type} ${qty} (${note})`);
  saveDb(db);
  res.json({ inventory: inv });
});

// Traders Approval, Commissions, Immutable Financial Adjustments
app.patch('/api/admin/traders/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const trader = db.traders.find((t) => t.id === req.params.id);
  if (!trader) {
    res.status(404).json({ error: 'التاجر غير موجود.' });
    return;
  }
  if (req.body?.status && ['pending', 'approved', 'suspended'].includes(req.body.status)) {
    trader.status = req.body.status;
    const user = db.users.find((u) => u.id === trader.userId);
    if (user) user.status = req.body.status === 'approved' ? 'active' : req.body.status;
    const store = db.partnerStores.find((s) => s.traderId === trader.id);
    if (store) store.active = req.body.status === 'approved';
  }
  if (req.body?.levelId) trader.levelId = sanitizeText(req.body.levelId, 80);
  if (req.body?.modelType && ['kassab_only', 'hybrid_approved'].includes(req.body.modelType)) {
    trader.modelType = req.body.modelType;
  }
  if ('customCommissionRate' in (req.body || {})) {
    if (req.body.customCommissionRate === null || req.body.customCommissionRate === '') {
      trader.customCommissionRate = null;
    } else {
      const rate = Number(req.body.customCommissionRate);
      if (!Number.isFinite(rate) || rate < 0 || rate > 100) {
        res.status(400).json({ error: 'يجب أن تكون نسبة الربح بين 0% و 100%.' });
        return;
      }
      trader.customCommissionRate = Number(rate.toFixed(2));
    }
  }
  if ('fixedCommission' in (req.body || {})) {
    if (req.body.fixedCommission === null || req.body.fixedCommission === '') {
      trader.fixedCommission = null;
    } else {
      const fixed = Number(req.body.fixedCommission);
      if (!Number.isFinite(fixed) || fixed < 0) {
        res.status(400).json({ error: 'العمولة الثابتة غير صالحة.' });
        return;
      }
      trader.fixedCommission = Number(fixed.toFixed(2));
    }
  }
  recordAudit(
    db,
    req.authUser!,
    'UPDATE_TRADER',
    'Trader',
    trader.id,
    `${trader.businessName} -> ${trader.status} (ربح %: ${trader.customCommissionRate ?? 'الافتراضي للمستوى'})`,
  );
  saveDb(db);
  res.json({ trader });
});

// Admin: Update default profit/commission percentage per approved trader level
app.patch('/api/admin/trader-levels/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const level = db.traderLevels.find((l) => l.id === req.params.id);
  if (!level) {
    res.status(404).json({ error: 'مستوى التاجر غير موجود.' });
    return;
  }
  if (req.body?.commissionRatePercent !== undefined) {
    const rate = Number(req.body.commissionRatePercent);
    if (!Number.isFinite(rate) || rate < 0 || rate > 100) {
      res.status(400).json({ error: 'يجب أن تكون نسبة الربح بين 0% و 100%.' });
      return;
    }
    level.commissionRatePercent = Number(rate.toFixed(2));
  }
  if (req.body?.discountBonusPercent !== undefined) {
    const bonus = Number(req.body.discountBonusPercent);
    if (Number.isFinite(bonus) && bonus >= 0 && bonus <= 100) {
      level.discountBonusPercent = Number(bonus.toFixed(2));
    }
  }
  if (req.body?.minMonthlySales !== undefined) {
    const minSales = Number(req.body.minMonthlySales);
    if (Number.isFinite(minSales) && minSales >= 0) level.minMonthlySales = minSales;
  }
  if (req.body?.minOrders !== undefined) {
    const minOrd = Number(req.body.minOrders);
    if (Number.isFinite(minOrd) && minOrd >= 0) level.minOrders = Math.floor(minOrd);
  }
  if (req.body?.perks !== undefined) level.perks = sanitizeText(req.body.perks, 300);

  recordAudit(
    db,
    req.authUser!,
    'UPDATE_TRADER_LEVEL_PROFIT',
    'TraderLevel',
    level.id,
    `${level.name} — نسبة الربح: ${level.commissionRatePercent}%`,
  );
  saveDb(db);
  res.json({ level, traderLevels: db.traderLevels });
});

// Admin: Update Vodafone Cash, Bank Transfer, and COD payment settings
app.patch('/api/admin/settings/payment', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const prev = db.companySettings.paymentSettings || { ...DEFAULT_PAYMENT_SETTINGS };
  const body = req.body || {};
  db.companySettings.paymentSettings = {
    codEnabled: typeof body.codEnabled === 'boolean' ? body.codEnabled : prev.codEnabled,
    vodafoneCashEnabled:
      typeof body.vodafoneCashEnabled === 'boolean' ? body.vodafoneCashEnabled : prev.vodafoneCashEnabled,
    vodafoneCashNumber:
      body.vodafoneCashNumber !== undefined
        ? sanitizeText(body.vodafoneCashNumber, 30).replace(/[^\d+\s-]/g, '')
        : prev.vodafoneCashNumber,
    vodafoneCashHolder:
      body.vodafoneCashHolder !== undefined ? sanitizeText(body.vodafoneCashHolder, 120) : prev.vodafoneCashHolder,
    bankTransferEnabled:
      typeof body.bankTransferEnabled === 'boolean' ? body.bankTransferEnabled : prev.bankTransferEnabled,
    bankName: body.bankName !== undefined ? sanitizeText(body.bankName, 120) : prev.bankName,
    bankAccountHolder:
      body.bankAccountHolder !== undefined ? sanitizeText(body.bankAccountHolder, 140) : prev.bankAccountHolder,
    bankAccountNumber:
      body.bankAccountNumber !== undefined
        ? sanitizeText(body.bankAccountNumber, 60).replace(/[^0-9A-Za-z\s-]/g, '')
        : prev.bankAccountNumber,
    bankIban:
      body.bankIban !== undefined
        ? sanitizeText(body.bankIban, 60).toUpperCase().replace(/[^0-9A-Z\s]/g, '')
        : prev.bankIban,
    paymentInstructions:
      body.paymentInstructions !== undefined ? sanitizeText(body.paymentInstructions, 500) : prev.paymentInstructions,
  };
  recordAudit(
    db,
    req.authUser!,
    'UPDATE_PAYMENT_SETTINGS',
    'CompanySettings',
    'paymentSettings',
    `تحديث إعدادات الدفع (فودافون كاش / تحويل بنكي / عند الاستلام)`,
  );
  saveDb(db);
  res.json({ paymentSettings: db.companySettings.paymentSettings });
});

// Admin: Update Company Info, About, Vision, Mission, Goals, Working Hours, and Policies
app.patch('/api/admin/settings/company', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const s = db.companySettings;
  const b = req.body || {};
  if (b.arabicName !== undefined) s.arabicName = sanitizeText(b.arabicName, 160) || s.arabicName;
  if (b.tagline !== undefined) s.tagline = sanitizeText(b.tagline, 300);
  if (b.address !== undefined) s.address = sanitizeText(b.address, 240) || s.address;
  if (b.phone !== undefined) s.phone = sanitizeText(b.phone, 30) || s.phone;
  if (b.website !== undefined) s.website = sanitizeUrl(b.website) || s.website;
  if (b.googleMapsUrl !== undefined) s.googleMapsUrl = sanitizeUrl(b.googleMapsUrl) || s.googleMapsUrl;
  if (b.solitaireYoutube !== undefined) s.solitaireYoutube = sanitizeUrl(b.solitaireYoutube) || s.solitaireYoutube;
  if (b.about !== undefined) s.about = sanitizeText(b.about, 1500);
  if (b.vision !== undefined) s.vision = sanitizeText(b.vision, 600);
  if (b.mission !== undefined) s.mission = sanitizeText(b.mission, 600);
  if (b.goals !== undefined) s.goals = sanitizeText(b.goals, 800);
  if (b.workingHours !== undefined) s.workingHours = sanitizeText(b.workingHours, 200);
  if (b.privacyPolicy !== undefined) s.privacyPolicy = sanitizeText(b.privacyPolicy, 2000);
  if (b.termsPolicy !== undefined) s.termsPolicy = sanitizeText(b.termsPolicy, 2000);
  if (b.returnPolicy !== undefined) s.returnPolicy = sanitizeText(b.returnPolicy, 2000);
  recordAudit(db, req.authUser!, 'UPDATE_COMPANY_SETTINGS', 'CompanySettings', 'company', 'تحديث بيانات الشركة والسياسات');
  saveDb(db);
  res.json({ companySettings: s });
});

// Admin: Dynamic Delivery Zones CRUD
app.post('/api/admin/delivery-zones', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const b = req.body || {};
  const governorate = sanitizeText(b.governorate, 80);
  const city = sanitizeText(b.city, 100);
  if (!governorate || !city) {
    res.status(400).json({ error: 'يرجى إدخال اسم المحافظة والمدينة أو المركز.' });
    return;
  }
  const ts = new Date().toISOString();
  const zone: DeliveryZone = {
    id: makeId('zone'),
    governorate,
    city,
    area: sanitizeText(b.area, 120) || 'عام',
    allowRetail: Boolean(b.allowRetail),
    allowWholesale: b.allowWholesale !== false,
    deliveryFee: Math.max(0, Number(b.deliveryFee) || 0),
    minOrderAmount: Math.max(0, Number(b.minOrderAmount) || 0),
    freeDeliveryThreshold:
      b.freeDeliveryThreshold !== null && b.freeDeliveryThreshold !== '' && Number(b.freeDeliveryThreshold) > 0
        ? Number(b.freeDeliveryThreshold)
        : null,
    estimatedDelivery: sanitizeText(b.estimatedDelivery, 80) || '24 – 48 ساعة',
    active: b.active !== false,
    notes: sanitizeText(b.notes, 300),
    createdAt: ts,
    updatedAt: ts,
  };
  if (!Array.isArray(db.deliveryZones)) db.deliveryZones = [];
  db.deliveryZones.push(zone);
  recordAudit(db, req.authUser!, 'CREATE_DELIVERY_ZONE', 'DeliveryZone', zone.id, `${zone.governorate} - ${zone.city} (${zone.area})`);
  saveDb(db);
  res.status(201).json({ zone });
});

app.patch('/api/admin/delivery-zones/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const zone = (db.deliveryZones || []).find((z) => z.id === req.params.id);
  if (!zone) {
    res.status(404).json({ error: 'المنطقة غير موجودة.' });
    return;
  }
  const b = req.body || {};
  if (b.governorate !== undefined) zone.governorate = sanitizeText(b.governorate, 80) || zone.governorate;
  if (b.city !== undefined) zone.city = sanitizeText(b.city, 100) || zone.city;
  if (b.area !== undefined) zone.area = sanitizeText(b.area, 120) || 'عام';
  if (typeof b.allowRetail === 'boolean') zone.allowRetail = b.allowRetail;
  if (typeof b.allowWholesale === 'boolean') zone.allowWholesale = b.allowWholesale;
  if (b.deliveryFee !== undefined) zone.deliveryFee = Math.max(0, Number(b.deliveryFee) || 0);
  if (b.minOrderAmount !== undefined) zone.minOrderAmount = Math.max(0, Number(b.minOrderAmount) || 0);
  if (b.freeDeliveryThreshold !== undefined) {
    zone.freeDeliveryThreshold =
      b.freeDeliveryThreshold === null || b.freeDeliveryThreshold === '' || Number(b.freeDeliveryThreshold) <= 0
        ? null
        : Number(b.freeDeliveryThreshold);
  }
  if (b.estimatedDelivery !== undefined) zone.estimatedDelivery = sanitizeText(b.estimatedDelivery, 80) || '24 – 48 ساعة';
  if (typeof b.active === 'boolean') zone.active = b.active;
  if (b.notes !== undefined) zone.notes = sanitizeText(b.notes, 300);
  zone.updatedAt = new Date().toISOString();
  recordAudit(db, req.authUser!, 'UPDATE_DELIVERY_ZONE', 'DeliveryZone', zone.id, `${zone.governorate} - ${zone.city} (نشط: ${zone.active})`);
  saveDb(db);
  res.json({ zone });
});

app.delete('/api/admin/delivery-zones/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const prevLen = (db.deliveryZones || []).length;
  db.deliveryZones = (db.deliveryZones || []).filter((z) => z.id !== req.params.id);
  if (db.deliveryZones.length === prevLen) {
    res.status(404).json({ error: 'المنطقة غير موجودة.' });
    return;
  }
  recordAudit(db, req.authUser!, 'DELETE_DELIVERY_ZONE', 'DeliveryZone', req.params.id, 'حذف منطقة توصيل');
  saveDb(db);
  res.json({ ok: true });
});

// Admin: Database Backups (create, list, download)
app.get('/api/admin/backups', requireRoles('admin'), (_req, res) => {
  ensureDirectories();
  const files = fs
    .readdirSync(BACKUPS_DIR)
    .filter((f) => f.endsWith('.json'))
    .map((name) => {
      const stat = fs.statSync(path.join(BACKUPS_DIR, name));
      return { name, sizeBytes: stat.size, createdAt: stat.mtime.toISOString() };
    })
    .sort((a, b) => Date.parse(b.createdAt) - Date.parse(a.createdAt))
    .slice(0, 30);
  res.json({ backups: files });
});

app.post('/api/admin/backups', requireRoles('admin'), (req: AuthedRequest, res) => {
  ensureDirectories();
  const db = getDb();
  const stamp = new Date().toISOString().replace(/[:.]/g, '-');
  const fileName = `kassab-db-backup-${stamp}.json`;
  fs.writeFileSync(path.join(BACKUPS_DIR, fileName), JSON.stringify(db, null, 2), 'utf8');
  recordAudit(db, req.authUser!, 'CREATE_BACKUP', 'Database', fileName, 'إنشاء نسخة احتياطية يدوية لقاعدة البيانات');
  saveDb(db);
  res.status(201).json({ fileName });
});

app.get('/api/admin/backups/:filename', requireRoles('admin'), (req, res) => {
  const safeName = path.basename(String(req.params.filename || ''));
  if (!safeName.endsWith('.json') || !/^[a-zA-Z0-9._-]+$/.test(safeName)) {
    res.status(400).json({ error: 'اسم ملف غير صالح.' });
    return;
  }
  const fullPath = path.resolve(BACKUPS_DIR, safeName);
  if (!fullPath.startsWith(BACKUPS_DIR) || !fs.existsSync(fullPath)) {
    res.status(404).json({ error: 'النسخة الاحتياطية غير موجودة.' });
    return;
  }
  res.setHeader('Content-Type', 'application/json; charset=utf-8');
  res.setHeader('Content-Disposition', `attachment; filename="${safeName}"`);
  res.sendFile(fullPath);
});

app.post('/api/admin/financial/adjust', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const traderId = sanitizeText(req.body?.traderId, 80);
  const amount = Number(req.body?.amount);
  const type: 'payout' | 'adjustment' | 'return' =
    req.body?.type === 'payout' || req.body?.type === 'return' ? req.body.type : 'adjustment';
  const direction: 'credit' | 'debit' = req.body?.direction === 'credit' ? 'credit' : 'debit';
  const reason = sanitizeText(req.body?.reason, 400);
  if (!traderId || !Number.isFinite(amount) || amount <= 0 || !reason) {
    res.status(400).json({ error: 'أدخل التاجر والمبلغ والسبب بشكل صحيح.' });
    return;
  }
  const ts = new Date().toISOString();
  const tx = {
    id: makeId('ftx'),
    traderId,
    orderId: null,
    type,
    direction,
    amount: Number(amount.toFixed(2)),
    reason,
    referenceId: sanitizeText(req.body?.referenceId, 80) || null,
    createdByUserId: req.authUser!.id,
    createdByName: req.authUser!.name,
    createdAt: ts,
  };
  db.financialTransactions.unshift(tx);
  if (type === 'payout') {
    db.settlements.unshift({
      id: makeId('stl'),
      traderId,
      amount: tx.amount,
      method: sanitizeText(req.body?.method, 80) || 'تحويل بنكي / نقدي',
      note: reason,
      status: 'recorded',
      originalTransactionId: tx.id,
      createdByName: req.authUser!.name,
      createdAt: ts,
    });
  }
  recordAudit(db, req.authUser!, 'FINANCIAL_LEDGER_ENTRY', 'FinancialTransaction', tx.id, `${type} ${tx.amount} — ${reason}`);
  saveDb(db);
  res.status(201).json({ transaction: tx });
});

// Delivery Agents
app.post('/api/admin/agents', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 120);
  const email = sanitizeText(req.body?.email, 160).toLowerCase();
  const phone = sanitizeText(req.body?.phone, 30);
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  const areaCoverage = sanitizeText(req.body?.areaCoverage, 160) || 'شبين القناطر والقليوبية';
  if (!name || !email || !phone || password.length < 6) {
    res.status(400).json({ error: 'أدخل اسم المندوب والبريد والهاتف وكلمة مرور (6 أحرف على الأقل).' });
    return;
  }
  if (db.users.some((u) => u.email.toLowerCase() === email)) {
    res.status(409).json({ error: 'البريد مسجل بالفعل.' });
    return;
  }
  const { hash, salt } = hashPassword(password);
  const ts = new Date().toISOString();
  const userId = makeId('usr');
  const agentId = makeId('agt');
  db.users.push({
    id: userId,
    name,
    email,
    phone,
    whatsapp: phone,
    role: 'agent',
    customerType: 'retail',
    governorate: 'القليوبية',
    city: 'شبين القناطر',
    address: areaCoverage,
    addresses: [],
    status: 'active',
    agentId,
    createdAt: ts,
    passwordHash: hash,
    passwordSalt: salt,
  });
  const agent = {
    id: agentId,
    userId,
    name,
    phone,
    areaCoverage,
    vehicleNote: sanitizeText(req.body?.vehicleNote, 120),
    active: true,
  };
  db.deliveryAgents.push(agent);
  recordAudit(db, req.authUser!, 'CREATE_AGENT', 'DeliveryAgent', agentId, name);
  saveDb(db);
  res.status(201).json({ agent });
});

// Staff / Roles Management
app.post('/api/admin/users', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 120);
  const email = sanitizeText(req.body?.email, 160).toLowerCase();
  const phone = sanitizeText(req.body?.phone, 30);
  const role = req.body?.role as UserRole;
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (!name || !email || !['admin', 'sales', 'warehouse', 'support', 'agent', 'trader', 'customer'].includes(role) || password.length < 6) {
    res.status(400).json({ error: 'بيانات الموظف أو الصلاحية غير مكتملة.' });
    return;
  }
  if (db.users.some((u) => u.email.toLowerCase() === email)) {
    res.status(409).json({ error: 'البريد مسجل بالفعل.' });
    return;
  }
  const { hash, salt } = hashPassword(password);
  const user: DbUser = {
    id: makeId('usr'),
    name,
    email,
    phone,
    whatsapp: phone,
    role,
    customerType: 'retail',
    governorate: 'القليوبية',
    city: 'شبين القناطر',
    address: '',
    addresses: [],
    status: 'active',
    createdAt: new Date().toISOString(),
    passwordHash: hash,
    passwordSalt: salt,
  };
  db.users.push(user);
  recordAudit(db, req.authUser!, 'CREATE_STAFF', 'User', user.id, `${name} (${role})`);
  saveDb(db);
  res.status(201).json({ user: toPublicUser(user) });
});

// Offers & Discounts & Coupons
app.post('/api/admin/offers', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const title = sanitizeText(req.body?.title, 160);
  if (!title) {
    res.status(400).json({ error: 'أدخل اسم العرض.' });
    return;
  }
  const offer = {
    id: makeId('ofr'),
    title,
    description: sanitizeText(req.body?.description, 500),
    imageUrl: sanitizeUrl(req.body?.imageUrl),
    isIllustrativeImage: true,
    offerType: req.body?.offerType || 'limited',
    targetAudience: req.body?.targetAudience || 'all',
    startDate: sanitizeText(req.body?.startDate, 30) || new Date().toISOString().slice(0, 10),
    endDate: sanitizeText(req.body?.endDate, 30) || '',
    minPurchase: Math.max(0, Number(req.body?.minPurchase) || 0),
    discountType: (req.body?.discountType === 'fixed' ? 'fixed' : 'percent') as 'fixed' | 'percent',
    discountValue: Math.max(0, Number(req.body?.discountValue) || 0),
    maxDiscount: Math.max(0, Number(req.body?.maxDiscount) || 0),
    usageLimit: Math.max(0, Number(req.body?.usageLimit) || 0),
    usedCount: 0,
    budget: Math.max(0, Number(req.body?.budget) || 0),
    costBearer: (req.body?.costBearer || 'company') as 'company' | 'trader' | 'shared',
    stackable: Boolean(req.body?.stackable),
    status: (req.body?.status === 'active' ? 'active' : 'pending_approval') as 'active' | 'pending_approval',
    conditions: sanitizeText(req.body?.conditions, 400),
    approvedBy: req.body?.status === 'active' ? req.authUser!.name : null,
    createdAt: new Date().toISOString(),
  };
  db.offers.unshift(offer);
  if (offer.status === 'active') {
    pushNotification(db, `offer_active_${offer.id}`, 'عرض جديد من كساب', offer.title, {
      targetRole: 'all',
      linkView: 'offers',
    });
  }
  recordAudit(db, req.authUser!, 'CREATE_OFFER', 'Offer', offer.id, title);
  saveDb(db);
  res.status(201).json({ offer });
});

app.patch('/api/admin/offers/:id', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const offer = db.offers.find((o) => o.id === req.params.id);
  if (!offer) {
    res.status(404).json({ error: 'العرض غير موجود.' });
    return;
  }
  if (req.body?.status) {
    offer.status = req.body.status;
    if (offer.status === 'active') offer.approvedBy = req.authUser!.name;
  }
  recordAudit(db, req.authUser!, 'UPDATE_OFFER', 'Offer', offer.id, `${offer.title} -> ${offer.status}`);
  saveDb(db);
  res.json({ offer });
});

app.post('/api/admin/coupons', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const code = sanitizeText(req.body?.code, 40).toUpperCase();
  if (!code) {
    res.status(400).json({ error: 'أدخل كود الكوبون.' });
    return;
  }
  const coupon = {
    id: makeId('cpn'),
    code,
    offerId: null,
    discountType: (req.body?.discountType === 'fixed' ? 'fixed' : 'percent') as 'fixed' | 'percent',
    discountValue: Math.max(0, Number(req.body?.discountValue) || 0),
    maxDiscount: Math.max(0, Number(req.body?.maxDiscount) || 0),
    minPurchase: Math.max(0, Number(req.body?.minPurchase) || 0),
    targetAudience: req.body?.targetAudience || 'all',
    usageLimit: Math.max(0, Number(req.body?.usageLimit) || 0),
    usedCount: 0,
    startDate: sanitizeText(req.body?.startDate, 30) || new Date().toISOString().slice(0, 10),
    endDate: sanitizeText(req.body?.endDate, 30) || '',
    active: true,
  };
  db.coupons.unshift(coupon);
  recordAudit(db, req.authUser!, 'CREATE_COUPON', 'Coupon', coupon.id, code);
  saveDb(db);
  res.status(201).json({ coupon });
});

// Rewards & Gifts & Gift Inventory
app.post('/api/admin/rewards', requireRoles('admin'), (req: AuthedRequest, res) => {
  const db = getDb();
  const name = sanitizeText(req.body?.name, 140);
  const thresholdAmount = Math.max(0, Number(req.body?.thresholdAmount) || 0);
  if (!name || thresholdAmount <= 0) {
    res.status(400).json({ error: 'أدخل اسم الهدية وحد الشراء المطلوب.' });
    return;
  }
  const ts = new Date().toISOString();
  const rewardId = makeId('rwd');
  const reward = {
    id: rewardId,
    name,
    description: sanitizeText(req.body?.description, 300),
    imageUrl: sanitizeUrl(req.body?.imageUrl),
    isIllustrativeImage: true,
    rewardType: req.body?.rewardType || 'special_gift',
    productId: sanitizeText(req.body?.productId, 80) || null,
    giftQuantity: Math.max(1, Number(req.body?.giftQuantity) || 1),
    illustrativeValue: Math.max(0, Number(req.body?.illustrativeValue) || 0),
    active: true,
  };
  const rule = {
    id: makeId('rrl'),
    name: sanitizeText(req.body?.ruleName, 140) || `هدية عند شراء ${thresholdAmount} ج`,
    targetAudience: req.body?.targetAudience || 'all',
    thresholdAmount,
    rewardId,
    giftQuantity: reward.giftQuantity,
    maxGrants: Math.max(0, Number(req.body?.maxGrants) || 0),
    grantedCount: 0,
    active: true,
    startDate: sanitizeText(req.body?.startDate, 30) || ts.slice(0, 10),
    endDate: sanitizeText(req.body?.endDate, 30) || '',
  };
  const inv = {
    id: makeId('ginv'),
    rewardId,
    onHand: Math.max(0, Number(req.body?.initialGiftStock) || 0),
    reserved: 0,
    updatedAt: ts,
  };
  db.rewards.unshift(reward);
  db.rewardRules.unshift(rule);
  db.giftInventory.unshift(inv);
  recordAudit(db, req.authUser!, 'CREATE_REWARD', 'Reward', rewardId, `${name} (${thresholdAmount})`);
  saveDb(db);
  res.status(201).json({ reward, rule, inventory: inv });
});

// Supplier Requests (Admin updates)
app.patch('/api/admin/supplier-requests/:id', requireRoles('admin', 'warehouse'), (req: AuthedRequest, res) => {
  const db = getDb();
  const sr = db.supplierRequests.find((r) => r.id === req.params.id);
  if (!sr) {
    res.status(404).json({ error: 'الطلب غير موجود.' });
    return;
  }
  if (req.body?.status) sr.status = req.body.status;
  recordAudit(db, req.authUser!, 'UPDATE_SUPPLIER_REQ', 'SupplierRequest', sr.id, sr.status);
  saveDb(db);
  res.json({ request: sr });
});

// Reports API
app.get('/api/admin/reports', requireRoles('admin', 'sales'), (req: AuthedRequest, res) => {
  const db = getDb();
  const period = req.query.period === 'daily' ? 'daily' : req.query.period === 'weekly' ? 'weekly' : 'monthly';
  const now = Date.now();
  const windowMs = period === 'daily' ? 86400000 : period === 'weekly' ? 7 * 86400000 : 30 * 86400000;
  const recentOrders = db.orders.filter((o) => now - new Date(o.createdAt).getTime() <= windowMs);
  const completed = recentOrders.filter((o) => o.status === 'delivered');

  const productTotals = new Map<string, { name: string; qty: number; revenue: number }>();
  for (const ord of completed) {
    for (const oi of db.orderItems.filter((i) => i.orderId === ord.id && !i.isGift)) {
      const prev = productTotals.get(oi.productId) || { name: oi.productName, qty: 0, revenue: 0 };
      prev.qty += oi.quantity;
      prev.revenue += oi.lineTotal || 0;
      productTotals.set(oi.productId, prev);
    }
  }

  const agentPerf = db.deliveryAgents.map((a) => ({
    id: a.id,
    name: a.name,
    assigned: recentOrders.filter((o) => o.assignedAgentId === a.id).length,
    delivered: recentOrders.filter((o) => o.assignedAgentId === a.id && o.status === 'delivered').length,
    failed: recentOrders.filter((o) => o.assignedAgentId === a.id && o.status === 'failed_delivery').length,
  }));

  res.json({
    period,
    totalOrders: recentOrders.length,
    completedOrders: completed.length,
    cancelledOrders: recentOrders.filter((o) => o.status === 'cancelled').length,
    delayedOrders: recentOrders.filter((o) => o.status === 'delayed').length,
    retailSales: completed.filter((o) => o.orderType === 'retail').reduce((s, o) => s + (o.total || 0), 0),
    wholesaleSales: completed.filter((o) => o.orderType === 'wholesale').reduce((s, o) => s + (o.total || 0), 0),
    discountsCost: completed.reduce((s, o) => s + o.discountTotal, 0),
    giftsGranted: db.rewardTransactions.filter((r) => r.status === 'granted').length,
    commissionsTotal: db.commissions.filter((c) => c.status !== 'reversed').reduce((s, c) => s + c.commissionAmount, 0),
    openComplaints: db.complaints.filter((c) => c.status === 'open' || c.status === 'in_progress').length,
    topProducts: Array.from(productTotals.values()).sort((a, b) => b.qty - a.qty).slice(0, 10),
    agentPerformance: agentPerf,
    ordersExport: recentOrders.map((o) => ({
      orderNumber: o.orderNumber,
      customerName: o.customerName,
      orderType: o.orderType === 'wholesale' ? 'جملة' : 'تجزئة',
      paymentMethod: PAYMENT_METHOD_LABELS[o.paymentMethod || 'cod'],
      paymentStatus: PAYMENT_STATUS_LABELS[o.paymentStatus || 'unpaid'],
      status: ORDER_STATUS_LABELS[o.status],
      governorate: o.governorate,
      subtotal: o.subtotal ?? 'غير محدد',
      discount: o.discountTotal,
      total: o.total ?? 'غير محدد',
      createdAt: o.createdAt.slice(0, 10),
    })),
  });
});

// Broadcast Notification (In-app + WhatsApp/SMS readiness noted)
app.post('/api/admin/notifications', requireRoles('admin', 'sales', 'support'), (req: AuthedRequest, res) => {
  const db = getDb();
  const title = sanitizeText(req.body?.title, 120);
  const body = sanitizeText(req.body?.body, 400);
  const targetRole = req.body?.targetRole || 'all';
  if (!title || !body) {
    res.status(400).json({ error: 'أدخل عنوان الإشعار ومحتواه.' });
    return;
  }
  pushNotification(db, `manual_${Date.now()}_${Math.random()}`, title, body, { targetRole, linkView: 'home' });
  recordAudit(db, req.authUser!, 'SEND_NOTIFICATION', 'Notification', targetRole, title);
  saveDb(db);
  res.status(201).json({ ok: true });
});

// Start Server with Vite middleware in dev or dist static in prod
async function startServer() {
  const isProd = process.env.NODE_ENV === 'production';
  if (!isProd) {
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  } else {
    const distPath = path.resolve(process.cwd(), 'dist');
    app.get('/.well-known/assetlinks.json', (_req, res) => {
      const filePath = path.join(distPath, '.well-known', 'assetlinks.json');
      if (fs.existsSync(filePath)) {
        res.type('application/json').sendFile(filePath);
      } else {
        res.status(404).json({ error: 'assetlinks.json not configured yet' });
      }
    });
    app.use(express.static(distPath));
    app.get('*', (req, res, next) => {
      if (req.path.startsWith('/api/') || req.path.startsWith('/.well-known/')) return next();
      res.sendFile(path.join(distPath, 'index.html'));
    });
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`KASSAB COMPANY server running on http://localhost:${PORT}`);
  });
}

startServer();
