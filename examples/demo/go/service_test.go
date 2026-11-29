package ledger

import "testing"

func TestValidateAccount(t *testing.T) {
	svc := NewTransferService(NewMemoryLedger())
	if err := svc.ValidateAccount("abc"); err == nil {
		t.Fatalf("expected error for short account id")
	}
	if err := svc.ValidateAccount("user_1001"); err == nil {
		t.Fatalf("expected error for missing acct_ prefix")
	}
	if err := svc.ValidateAccount("acct_1001"); err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
}

func TestExecuteTransfer(t *testing.T) {
	store := NewMemoryLedger()
	audit := NewAuditMiddleware(store)
	svc := NewTransferService(audit)

	receipt, err := svc.ExecuteTransfer(TransferRequest{
		FromAccount: "acct_1001",
		ToAccount:   "acct_2002",
		AmountCents: 10000,
		Currency:    "USD",
		Reference:   "ref_001",
	})
	if err != nil {
		t.Fatalf("transfer failed: %v", err)
	}
	if receipt.FeeCents != 50 {
		t.Fatalf("want fee 50, got %d", receipt.FeeCents)
	}
	if got := store.Balance("acct_2002"); got != 9950 {
		t.Fatalf("want balance 9950, got %d", got)
	}
	if audit.EntryCount() != 3 {
		t.Fatalf("want 3 audited entries, got %d", audit.EntryCount())
	}
}

func TestComputeTransferFeeRounding(t *testing.T) {
	svc := NewTransferService(NewMemoryLedger())
	cases := []struct {
		amount int64
		want   int64
	}{
		{amount: 0, want: 0},
		{amount: 99, want: 0},
		{amount: 100, want: 1},
		{amount: 299, want: 1},
		{amount: 300, want: 2},
		{amount: 10000, want: 50},
	}
	for _, tc := range cases {
		if got := svc.ComputeTransferFee(tc.amount); got != tc.want {
			t.Fatalf("ComputeTransferFee(%d) = %d, want %d", tc.amount, got, tc.want)
		}
	}
}

func TestEstimateNetTransferAndCurrencyValidation(t *testing.T) {
	svc := NewTransferService(NewMemoryLedger())
	quote, err := svc.EstimateNetTransfer(300, "eur")
	if err != nil {
		t.Fatalf("unexpected quote error: %v", err)
	}
	if quote.FeeCents != 2 || quote.SettledCents != 298 || quote.Currency != "EUR" {
		t.Fatalf("unexpected quote: %+v", quote)
	}
	if _, err := svc.EstimateNetTransfer(300, "XYZ"); err == nil {
		t.Fatalf("expected unsupported currency error")
	}
}

func TestRejectSelfTransfer(t *testing.T) {
	svc := NewTransferService(NewMemoryLedger())
	_, err := svc.ExecuteTransfer(TransferRequest{
		FromAccount: "acct_1001",
		ToAccount:   "acct_1001",
		AmountCents: 500,
		Currency:    "USD",
		Reference:   "ref_self",
	})
	if err == nil {
		t.Fatalf("expected self-transfer to be rejected")
	}
}

func TestExecuteBatchTransfers(t *testing.T) {
	store := NewMemoryLedger()
	audit := NewAuditMiddleware(store)
	svc := NewTransferService(audit)

	summary, err := svc.ExecuteBatchTransfers([]TransferRequest{
		{FromAccount: "acct_1001", ToAccount: "acct_2002", AmountCents: 4000, Currency: "USD", Reference: "b1"},
		{FromAccount: "acct_1001", ToAccount: "acct_3003", AmountCents: 6000, Currency: "USD", Reference: "b2"},
	})
	if err != nil {
		t.Fatalf("batch transfer failed: %v", err)
	}
	if summary.Completed != 2 || summary.TotalSent != 10000 {
		t.Fatalf("unexpected batch summary: %+v", summary)
	}
	if store.Balance("acct_platform_fees") != 50 {
		t.Fatalf("expected 50 cents total fees, got %d", store.Balance("acct_platform_fees"))
	}
}
