package tenant

// Record stores tenant-owned payload data.
type Record struct {
	TenantID int
	Secret   int
	PublicID int
}

// Request represents a tenant-scoped read request.
type Request struct {
	CallerTenant int
	RecordIndex  int
}

// Response carries only tenant-authorized data and public status.
type Response struct {
	Allowed   bool
	PublicLen int
	Value     int
}

// Store holds tenant records in a fixed-capacity slice (Phase 1 Core Go IR).
type Store struct {
	records []Record
}

// NewStore creates a Store seeded with the provided records.
func NewStore(records []Record) *Store {
	copied := make([]Record, len(records))
	copy(copied, records)
	return &Store{records: copied}
}

// HandleRequest enforces tenant isolation: callers receive Value only when
// CallerTenant matches the target record's TenantID.
func HandleRequest(s *Store, req Request) Response {
	if s == nil || req.RecordIndex < 0 || req.RecordIndex >= len(s.records) {
		return Response{Allowed: false, PublicLen: 0, Value: 0}
	}
	rec := s.records[req.RecordIndex]
	if rec.TenantID != req.CallerTenant {
		return Response{Allowed: false, PublicLen: 0, Value: 0}
	}
	return Response{Allowed: true, PublicLen: rec.PublicID, Value: rec.Secret}
}
