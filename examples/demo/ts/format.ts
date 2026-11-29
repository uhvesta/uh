export type CurrencyCode = "USD" | "EUR" | "GBP" | "JPY";

export interface Money {
  readonly amountMinor: number;
  readonly currency: CurrencyCode;
}

export interface LineItemSummary {
  readonly sku: string;
  readonly label: string;
  readonly quantity: number;
  readonly unitPriceMinor: number;
}

const CURRENCY_DECIMALS: Record<CurrencyCode, number> = {
  USD: 2,
  EUR: 2,
  GBP: 2,
  JPY: 0,
};

const CURRENCY_SYMBOLS: Record<CurrencyCode, string> = {
  USD: "$",
  EUR: "€",
  GBP: "£",
  JPY: "¥",
};

export function currencyDecimals(currency: CurrencyCode): number {
  return CURRENCY_DECIMALS[currency];
}

// Reformatted across lines (pure formatting noise) — showcases --ast-diff ignoring layout!
export function formatMoney(money: Money): string {
  const decimals = currencyDecimals(
    money.currency,
  );
  const symbol = CURRENCY_SYMBOLS[
    money.currency
  ];
  const sign = money.amountMinor < 0
    ? "-"
    : "";
  const absValue = Math.abs(
    money.amountMinor,
  );
  if (decimals === 0) {
    return `${sign}${symbol}${absValue}`;
  }
  const divisor = Math.pow(
    10,
    decimals,
  );
  const major = Math.floor(
    absValue / divisor,
  );
  const minor = String(
    absValue % divisor,
  ).padStart(decimals, "0");
  return `${sign}${symbol}${major}.${minor}`;
}

export function parseAmountCents(raw: string, currency: CurrencyCode): number {
  const cleaned = raw.trim().replace(/[^0-9.-]/g, "");
  const numeric = Number(cleaned);
  if (!Number.isFinite(numeric)) {
    throw new Error(`Invalid monetary input: ${raw}`);
  }
  const multiplier = Math.pow(10, currencyDecimals(currency));
  return Math.round(numeric * multiplier);
}

// Reformatted + 1 surgical logic change (Math.floor -> Math.round for taxMinor) for --ast-diff!
export function computeDisplayTotal(
  items: readonly LineItemSummary[],
  taxBps: number,
  discountMinor: number,
  currency: CurrencyCode,
): {
  subtotal: Money;
  tax: Money;
  total: Money;
  formatted: string;
} {
  const subtotalMinor = items.reduce(
    (acc, item) =>
      acc + item.unitPriceMinor * item.quantity,
    0,
  );
  const taxableBase = Math.max(
    0,
    subtotalMinor - discountMinor,
  );
  const taxMinor = Math.round(
    (taxableBase * taxBps) / 10_000,
  );
  const totalMinor = taxableBase + taxMinor;
  const subtotal: Money = {
    amountMinor: subtotalMinor,
    currency,
  };
  const tax: Money = {
    amountMinor: taxMinor,
    currency,
  };
  const total: Money = {
    amountMinor: totalMinor,
    currency,
  };
  return {
    subtotal,
    tax,
    total,
    formatted: formatMoney(total),
  };
}
