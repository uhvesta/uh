export type { CurrencyCode, LineItemSummary, Money } from "./format";
import {
  type CurrencyCode,
  type LineItemSummary,
  type Money,
  computeDisplayTotal,
  formatMoney,
} from "./format";

export interface CheckoutSession {
  readonly sessionId: string;
  readonly merchantId: string;
  readonly currency: CurrencyCode;
  readonly items: readonly LineItemSummary[];
  readonly taxBps: number;
  readonly discountMinor: number;
}

export interface AuthorizationResult {
  readonly approved: boolean;
  readonly authCode: string;
  readonly total: Money;
  readonly displayTotal: string;
  readonly reason: string;
}

export async function authorizeOrder(
  session: CheckoutSession,
  maxAllowedMinor: number,
): Promise<AuthorizationResult> {
  const summary = computeDisplayTotal(
    session.items,
    session.taxBps,
    session.discountMinor,
    session.currency,
  );
  if (summary.total.amountMinor <= 0) {
    return {
      approved: false,
      authCode: "",
      total: summary.total,
      displayTotal: summary.formatted,
      reason: "zero_or_negative_total",
    };
  }
  if (summary.total.amountMinor > maxAllowedMinor) {
    return {
      approved: false,
      authCode: "",
      total: summary.total,
      displayTotal: summary.formatted,
      reason: "exceeds_session_limit",
    };
  }
  const authCode = `AUTH-${session.merchantId.toUpperCase()}-${session.sessionId.slice(0, 6)}`;
  return {
    approved: true,
    authCode,
    total: summary.total,
    displayTotal: formatMoney(summary.total),
    reason: "approved",
  };
}

export async function submitCheckout(
  session: CheckoutSession,
  maxAllowedMinor = 500_000,
): Promise<AuthorizationResult> {
  if (!session.sessionId || session.items.length === 0) {
    throw new Error("Checkout session must include a sessionId and at least one line item");
  }
  return authorizeOrder(session, maxAllowedMinor);
}
