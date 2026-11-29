package com.acmecore.gateway;

public class PaymentProcessorTest {
    public void testChargeApproved() {
        CardGateway gateway = new CardGateway("us-east", 500_000L);
        PaymentProcessor processor = new PaymentProcessor(gateway);
        String receipt = processor.charge("ord_1001", "merch_alpha", 12_500L, "USD");
        if (!receipt.contains("status=CAPTURED")) {
            throw new AssertionError("Expected CAPTURED receipt, got: " + receipt);
        }
        if (processor.capturedCount() != 1) {
            throw new AssertionError("Expected capturedCount=1");
        }
    }

    public void testTwoPhaseAuthorizeAndCapture() {
        CardGateway gateway = new CardGateway("us-west", 500_000L);
        PaymentProcessor processor = new PaymentProcessor(gateway);
        long authCode = processor.authorizeOnly("ord_3003", "merch_gamma", 22_000L, "GBP");
        if (authCode <= 100_000L || processor.pendingAuthCount() != 1) {
            throw new AssertionError("Expected pending authorization for ord_3003");
        }
        String receipt = processor.captureAuthorized("ord_3003", 22_000L, "GBP");
        if (!receipt.contains("status=CAPTURED") || processor.pendingAuthCount() != 0) {
            throw new AssertionError("Expected captured receipt and cleared pending auth");
        }
    }

    public void testRejectDuplicateOrder() {
        CardGateway gateway = new CardGateway("us-east", 500_000L);
        PaymentProcessor processor = new PaymentProcessor(gateway);
        processor.charge("ord_dup", "merch_alpha", 5_000L, "USD");
        boolean threw = false;
        try {
            processor.charge("ord_dup", "merch_alpha", 5_000L, "USD");
        } catch (IllegalStateException expected) {
            threw = true;
        }
        if (!threw) {
            throw new AssertionError("Expected duplicate charge to throw IllegalStateException");
        }
    }

    public void testRefundIssued() {
        CardGateway gateway = new CardGateway("eu-west", 500_000L);
        PaymentProcessor processor = new PaymentProcessor(gateway);
        processor.charge("ord_2002", "merch_beta", 8_400L, "EUR");
        String receipt = processor.refund("ord_2002", 8_400L, "EUR");
        if (!receipt.contains("status=REFUNDED")) {
            throw new AssertionError("Expected REFUNDED receipt, got: " + receipt);
        }
    }
}
