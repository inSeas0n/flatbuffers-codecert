import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.BugInjection.Historical.H2.Witness

open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.BugInjection.Historical.H2

/-- Negative control 2 (MUST FAIL): falsely claims clean `fbVerifyOffsetsClean` accepts 32-bit wrap `W2`. -/
theorem neg_02_uoffset_wrap_false_accept :
    fbVerifyOffsetsClean h2BufLen h2Tableo h2Soff h2Start h2Uoff = true := by
  decide
