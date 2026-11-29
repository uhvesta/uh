package ledger

import (
	"errors"
	"strings"
)

type TransferRequest struct {
	FromAccount string
	ToAccount   string
	AmountCents int64
	Currency    string
	Reference   string
}

type TransferReceipt struct {
	Reference     string
	AmountCents   int64
	FeeCents      int64
	SettledCents  int64
	SourceBalance int64
	DestBalance   int64
}

type BatchTransferSummary struct {
	Completed int
	TotalSent int64
	TotalFees int64
	Receipts  []*TransferReceipt
}

type TransferService struct {
	backend    LedgerBackend
	feeBps     int64
	feeAccount string
}

func NewTransferService(backend LedgerBackend) *TransferService {
	return &TransferService{
		backend:    backend,
		feeBps:     50,
		feeAccount: "acct_platform_fees",
	}
}

func (s *TransferService) ValidateAccount(accountID string) error {
	trimmed := strings.TrimSpace(accountID)
	if len(trimmed) < 4 {
		return errors.New("account id too short")
	}
	if !strings.HasPrefix(trimmed, "acct_") {
		return errors.New("account id must start with acct_")
	}
	return nil
}

func (s *TransferService) ComputeTransferFee(amountCents int64) int64 {
	if amountCents <= 0 {
		return 0
	}
	// Truncates sub-cent remainder; fixed in happy-path rounding commit.
	return (amountCents * s.feeBps) / 10000
}

func (s *TransferService) ExecuteTransfer(req TransferRequest) (*TransferReceipt, error) {
	if req.AmountCents <= 0 {
		return nil, errors.New("transfer amount must be positive")
	}
	if req.FromAccount == req.ToAccount {
		return nil, errors.New("source and destination accounts must differ")
	}
	if err := s.ValidateAccount(req.FromAccount); err != nil {
		return nil, err
	}
	if err := s.ValidateAccount(req.ToAccount); err != nil {
		return nil, err
	}
	fee := s.ComputeTransferFee(req.AmountCents)
	settled := req.AmountCents - fee

	if err := s.backend.PostEntry(req.FromAccount, -req.AmountCents); err != nil {
		return nil, err
	}
	if err := s.backend.PostEntry(req.ToAccount, settled); err != nil {
		return nil, err
	}
	if fee > 0 {
		if err := s.backend.PostEntry(s.feeAccount, fee); err != nil {
			return nil, err
		}
	}

	return &TransferReceipt{
		Reference:     req.Reference,
		AmountCents:   req.AmountCents,
		FeeCents:      fee,
		SettledCents:  settled,
		SourceBalance: s.backend.Balance(req.FromAccount),
		DestBalance:   s.backend.Balance(req.ToAccount),
	}, nil
}

func (s *TransferService) ExecuteBatchTransfers(reqs []TransferRequest) (*BatchTransferSummary, error) {
	summary := &BatchTransferSummary{
		Receipts: make([]*TransferReceipt, 0, len(reqs)),
	}
	for _, req := range reqs {
		if req.FromAccount == req.ToAccount {
			return nil, errors.New("batch contains self-transfer")
		}
		if err := s.ValidateAccount(req.FromAccount); err != nil {
			return nil, err
		}
		if err := s.ValidateAccount(req.ToAccount); err != nil {
			return nil, err
		}
	}
	for _, req := range reqs {
		receipt, err := s.ExecuteTransfer(req)
		if err != nil {
			return nil, err
		}
		summary.Completed++
		summary.TotalSent += receipt.AmountCents
		summary.TotalFees += receipt.FeeCents
		summary.Receipts = append(summary.Receipts, receipt)
	}
	return summary, nil
}
