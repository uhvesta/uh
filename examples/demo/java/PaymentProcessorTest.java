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
