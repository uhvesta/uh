package com.acmecore.gateway;

public interface SettlementChannel {
    String channelId();
    boolean supportsCurrency(String currency);
    long authorize(String merchantId, long amountCents, String currency);
    boolean capture(long authCode, long amountCents);
    boolean refund(long authCode, long amountCents);
}

public abstract class AbstractGateway implements SettlementChannel {
    protected final String region;
    protected final long maxSingleChargeCents;

    protected AbstractGateway(String region, long maxSingleChargeCents) {
        this.region = region;
        this.maxSingleChargeCents = maxSingleChargeCents;
    }

    public String region() {
        return region;
    }

    public long maxSingleChargeCents() {
        return maxSingleChargeCents;
    }

    protected void ensureWithinLimit(long amountCents) {
        if (amountCents <= 0) {
            throw new IllegalArgumentException("Amount must be positive");
        }
        if (amountCents > maxSingleChargeCents) {
            throw new IllegalArgumentException("Amount exceeds channel limit: " + maxSingleChargeCents);
        }
    }
}

public class CardGateway extends AbstractGateway {
    private long nextAuthCode = 100_000L;

    public CardGateway(String region, long maxSingleChargeCents) {
        super(region, maxSingleChargeCents);
    }

    @Override
    public String channelId() {
        return "card-" + region;
    }

    @Override
    public boolean supportsCurrency(String currency) {
        return "USD".equals(currency) || "EUR".equals(currency) || "GBP".equals(currency);
    }

    @Override
    public long authorize(String merchantId, long amountCents, String currency) {
        ensureWithinLimit(amountCents);
        if (!supportsCurrency(currency)) {
            throw new IllegalArgumentException("Unsupported currency: " + currency);
        }
        return ++nextAuthCode;
    }

    @Override
    public boolean capture(long authCode, long amountCents) {
        ensureWithinLimit(amountCents);
        return authCode > 100_000L;
    }

    @Override
    public boolean refund(long authCode, long amountCents) {
        ensureWithinLimit(amountCents);
        return authCode > 100_000L;
    }
}
