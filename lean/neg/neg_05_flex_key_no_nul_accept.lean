import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Historical.H5.Witness

open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.BugInjection.Historical.H5

/-- Negative control 5 (MUST FAIL): falsely claims post-#9072 `fbVerifyKeyClean` accepts NUL-free key `W5`. -/
theorem neg_05_flex_key_no_nul_accept :
    fbVerifyKeyClean h5KeyBytes = true := by
  decide
