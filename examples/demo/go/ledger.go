package ledger

import (
	"errors"
	"sync"
)

// LedgerBackend abstracts double-entry ledger persistence.
type LedgerBackend interface {
	PostEntry(accountID string, deltaCents int64) error
	Balance(accountID string) int64
	HasAccount(accountID string) bool
}

// EntryRecord captures a single posted ledger mutation.
type EntryRecord struct {
	AccountID  string
	DeltaCents int64
	Sequence   int64
}

// MemoryLedger is an in-memory double-entry ledger store.
type MemoryLedger struct {
	mu             sync.RWMutex
	balances       map[string]int64
	journal        []EntryRecord
	allowOverdraft bool
}

func NewMemoryLedger() *MemoryLedger {
	return &MemoryLedger{
		balances:       make(map[string]int64),
		journal:        make([]EntryRecord, 0, 64),
		allowOverdraft: true,
	}
}

func NewStrictMemoryLedger() *MemoryLedger {
	return &MemoryLedger{
		balances:       make(map[string]int64),
		journal:        make([]EntryRecord, 0, 64),
		allowOverdraft: false,
	}
}

func (m *MemoryLedger) PostEntry(accountID string, deltaCents int64) error {
	if accountID == "" {
		return errors.New("account id is required")
	}
	if deltaCents == 0 {
		return errors.New("delta must be non-zero")
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	nextBalance := m.balances[accountID] + deltaCents
	if !m.allowOverdraft && nextBalance < 0 {
		return errors.New("insufficient funds for account")
	}
	m.balances[accountID] = nextBalance
	m.journal = append(m.journal, EntryRecord{
		AccountID:  accountID,
		DeltaCents: deltaCents,
		Sequence:   int64(len(m.journal) + 1),
	})
	return nil
}

func (m *MemoryLedger) Balance(accountID string) int64 {
	m.mu.RLock()
	defer m.mu.RUnlock()
	return m.balances[accountID]
}

func (m *MemoryLedger) HasAccount(accountID string) bool {
	m.mu.RLock()
	defer m.mu.RUnlock()
	_, ok := m.balances[accountID]
	return ok
}

func (m *MemoryLedger) JournalLen() int {
	m.mu.RLock()
	defer m.mu.RUnlock()
	return len(m.journal)
}

func (m *MemoryLedger) SnapshotBalances() map[string]int64 {
	m.mu.RLock()
	defer m.mu.RUnlock()
	snapshot := make(map[string]int64, len(m.balances))
	for k, v := range m.balances {
		snapshot[k] = v
	}
	return snapshot
}

// AuditMiddleware wraps a LedgerBackend to record entry counts without altering balances.
// Left unchanged in refactor commits to demonstrate interface bridge hops.
type AuditMiddleware struct {
	next  LedgerBackend
	count int
}

func NewAuditMiddleware(next LedgerBackend) *AuditMiddleware {
	return &AuditMiddleware{next: next}
}

func (a *AuditMiddleware) PostEntry(accountID string, deltaCents int64) error {
	a.count++
	return a.next.PostEntry(accountID, deltaCents)
}

func (a *AuditMiddleware) Balance(accountID string) int64 {
	return a.next.Balance(accountID)
}

func (a *AuditMiddleware) HasAccount(accountID string) bool {
	return a.next.HasAccount(accountID)
}

func (a *AuditMiddleware) EntryCount() int {
	return a.count
}
