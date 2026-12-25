import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.BugInjection.Historical.H1.Witness

open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.BugInjection.Historical.H1

/-- Negative control 1 (MUST FAIL): falsely claims clean `fbVerifyVtableClean` accepts OOB vtable `W1`. -/
theorem neg_01_vtable_oob_false_accept :
    fbVerifyVtableClean h1BufLen h1Vtableo h1Vsize = true := by
  decide
