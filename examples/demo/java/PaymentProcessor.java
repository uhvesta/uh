package com.acmecore.gateway;

import java.util.HashMap;
import java.util.Map;

public class PaymentProcessor {
    private final SettlementChannel channel;
    private final Map<String, Long> authorizedByOrder = new HashMap<>();
    private final Map<String, Long> capturedByOrder = new HashMap<>();

    public PaymentProcessor(SettlementChannel channel) {
        this.channel = channel;
    }

    public void validateRequest(String orderId, String merchantId, long amountCents, String currency) {
        if (orderId == null || orderId.isBlank()) {
            throw new IllegalArgumentException("orderId is required");
        }
        if (merchantId == null || merchantId.isBlank()) {
            throw new IllegalArgumentException("merchantId is required");
        }
        if (amountCents <= 0) {
            throw new IllegalArgumentException("amountCents must be positive");
        }
        if (!channel.supportsCurrency(currency)) {
            throw new IllegalArgumentException("Unsupported currency: " + currency);
        }
    }

    public long authorizeOnly(String orderId, String merchantId, long amountCents, String currency) {
        validateRequest(orderId, merchantId, amountCents, currency);
        if (authorizedByOrder.containsKey(orderId) || capturedByOrder.containsKey(orderId)) {
            throw new IllegalStateException("Order already authorized: " + orderId);
        }
        long authCode = channel.authorize(merchantId, amountCents, currency);
        authorizedByOrder.put(orderId, authCode);
        return authCode;
    }

    public String captureAuthorized(String orderId, long amountCents, String currency) {
        Long authCode = authorizedByOrder.remove(orderId);
        if (authCode == null) {
            throw new IllegalStateException("No pending authorization for order: " + orderId);
        }
        boolean captured = channel.capture(authCode, amountCents);
        if (!captured) {
            throw new IllegalStateException("Capture failed for authCode=" + authCode);
        }
        capturedByOrder.put(orderId, authCode);
        return buildReceipt(orderId, authCode, amountCents, currency, "CAPTURED");
    }

    public String refund(String orderId, long amountCents, String currency) {
        Long authCode = capturedByOrder.get(orderId);
        if (authCode == null) {
            throw new IllegalStateException("No captured charge found for order: " + orderId);
        }
        if (amountCents <= 0) {
            throw new IllegalArgumentException("Refund amount must be positive");
        }
        boolean refunded = channel.refund(authCode, amountCents);
        if (!refunded) {
            throw new IllegalStateException("Refund rejected for authCode=" + authCode);
        }
        return buildReceipt(orderId, authCode, amountCents, currency, "REFUNDED");
    }

    public String buildReceipt(
            String orderId,
            long authCode,
            long amountCents,
            String currency,
            String status) {
        return String.format(
                "order=%s channel=%s auth=%d amount=%d %s status=%s",
                orderId,
                channel.channelId(),
                authCode,
                amountCents,
                currency,
                status);
    }

    public int capturedCount() {
        return capturedByOrder.size();
    }

    public int pendingAuthCount() {
        return authorizedByOrder.size();
    }

    // Reordered to bottom of class AND edited (2 lines changed inside body).
    public String charge(String orderId, String merchantId, long amountCents, String currency) {
        validateRequest(orderId, merchantId, amountCents, currency);
        if (capturedByOrder.containsKey(orderId) || authorizedByOrder.containsKey(orderId)) {
            throw new IllegalStateException("Duplicate order charge: " + orderId);
        }
        long authCode = channel.authorize(merchantId, amountCents, currency);
        boolean captured = channel.capture(authCode, amountCents);
        if (!captured) {
            throw new IllegalStateException("Capture failed for order=" + orderId + " authCode=" + authCode);
        }
        capturedByOrder.put(orderId, authCode);
        return buildReceipt(orderId, authCode, amountCents, currency, "CAPTURED");
    }
}
