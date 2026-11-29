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
