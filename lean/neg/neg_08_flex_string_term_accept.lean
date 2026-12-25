import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Mutants.M2.Witness

open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.BugInjection.Mutants.M2

/-- Negative control 8 (MUST FAIL): falsely claims clean `fbFlexStringTermClean` accepts truncated `FBT_STRING` `WM2`. -/
theorem neg_08_flex_string_term_accept :
    fbFlexStringTermClean m2BufLen m2StrOff m2StrLen = true := by
  decide
