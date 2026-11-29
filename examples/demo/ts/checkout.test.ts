import {
  type CheckoutSession,
  authorizeOrder,
  submitCheckout,
  validateCheckoutItems,
} from "./checkout";
import { computeDisplayTotal, formatMoney, parseAmountCents } from "./format";

export function testFormatMoney(): void {
  const usd = formatMoney({ amountMinor: 12345, currency: "USD" });
  if (usd !== "$123.45") {
    throw new Error(`Expected $123.45, got ${usd}`);
  }
  const negEur = formatMoney({ amountMinor: -505, currency: "EUR" });
  if (negEur !== "-€5.05") {
    throw new Error(`Expected -€5.05, got ${negEur}`);
  }
  const jpy = formatMoney({ amountMinor: 5000, currency: "JPY" });
  if (jpy !== "¥5000") {
    throw new Error(`Expected ¥5000, got ${jpy}`);
  }
  const parsed = parseAmountCents("$42.99", "USD");
  if (parsed !== 4299) {
    throw new Error(`Expected 4299, got ${parsed}`);
  }
}

export function testTaxRoundingAndValidation(): void {
  const totals = computeDisplayTotal(
    [{ sku: "sku_round", label: "Micro Credit", quantity: 1, unitPriceMinor: 333 }],
    750,
    0,
    "USD",
  );
  // 333 * 750 / 10000 = 24.975 -> rounds to 25 cents.
  if (totals.tax.amountMinor !== 25) {
    throw new Error(`Expected rounded tax 25, got ${totals.tax.amountMinor}`);
  }
  if (totals.total.amountMinor !== 358 || totals.formatted !== "$3.58") {
    throw new Error(`Unexpected rounded total: ${totals.formatted}`);
  }
  if (validateCheckoutItems([]) !== "empty_cart") {
    throw new Error("Expected empty_cart validation error");
  }
  const negQty = validateCheckoutItems([
    { sku: "sku_bad", label: "Invalid", quantity: 0, unitPriceMinor: 100 },
  ]);
  if (negQty !== "invalid_quantity:sku_bad") {
    throw new Error(`Unexpected item validation result: ${negQty}`);
  }
}

export async function testSubmitCheckout(): Promise<void> {
  const session: CheckoutSession = {
    sessionId: "sess_991827",
    merchantId: "acme_shop",
    currency: "USD",
    taxBps: 800,
    discountMinor: 500,
    items: [
      { sku: "sku_1", label: "Ledger Node", quantity: 2, unitPriceMinor: 2500 },
      { sku: "sku_2", label: "Audit Pack", quantity: 1, unitPriceMinor: 1000 },
    ],
  };
  const totals = computeDisplayTotal(session.items, session.taxBps, session.discountMinor, "USD");
  if (totals.subtotal.amountMinor !== 6000) {
    throw new Error(`Unexpected subtotal: ${totals.subtotal.amountMinor}`);
  }
  const result = await submitCheckout(session);
  if (!result.approved) {
    throw new Error(`Expected checkout approval, got ${result.reason}`);
  }
}

export async function testCheckoutRejectionPaths(): Promise<void> {
  const overDiscounted: CheckoutSession = {
    sessionId: "sess_disc_err",
    merchantId: "acme_shop",
    currency: "GBP",
    taxBps: 500,
    discountMinor: 5000,
    items: [{ sku: "sku_small", label: "Addon", quantity: 1, unitPriceMinor: 1000 }],
  };
  const discResult = await authorizeOrder(overDiscounted, 100_000);
  if (discResult.approved || discResult.reason !== "discount_exceeds_subtotal") {
    throw new Error(`Expected discount_exceeds_subtotal, got ${discResult.reason}`);
  }

  const overLimit: CheckoutSession = {
    sessionId: "sess_limit_err",
    merchantId: "acme_shop",
    currency: "USD",
    taxBps: 0,
    discountMinor: 0,
    items: [{ sku: "sku_big", label: "Enterprise Cluster", quantity: 1, unitPriceMinor: 900_000 }],
  };
  const limitResult = await authorizeOrder(overLimit, 500_000);
  if (limitResult.approved || limitResult.reason !== "exceeds_session_limit") {
    throw new Error(`Expected exceeds_session_limit, got ${limitResult.reason}`);
  }
}
