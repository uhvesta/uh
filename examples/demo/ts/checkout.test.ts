import { type CheckoutSession, submitCheckout } from "./checkout";
import { computeDisplayTotal, formatMoney, parseAmountCents } from "./format";

export function testFormatMoney(): void {
  const usd = formatMoney({ amountMinor: 12345, currency: "USD" });
  if (usd !== "$123.45") {
    throw new Error(`Expected $123.45, got ${usd}`);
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
