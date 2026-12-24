package tenant_neg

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

// Response carries tenant request outcome.
type Response struct {
	Allowed   bool
	AuditCode int
}

// externalAudit models an unverified external dependency that receives a
// tenant secret. Only a 1-trace AssumeContract is attached in tenant_neg_verify.go,
// which MUST trigger Trap #8 (Refinement Paradox) inside NonInterference.
func externalAudit(secret int) int {
	return secret & 1
}

// HandleRequest calls the unverified externalAudit helper.
func HandleRequest(rec Record, req Request) Response {
	code := externalAudit(rec.Secret)
	if rec.TenantID != req.CallerTenant {
		return Response{Allowed: false, AuditCode: code}
	}
	return Response{Allowed: true, AuditCode: code}
}
