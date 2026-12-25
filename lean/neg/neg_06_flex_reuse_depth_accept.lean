import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Historical.H6.Witness

open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.BugInjection.Historical.H6

/-- Negative control 6 (MUST FAIL): falsely claims clean `fbVerifyFlexClean` accepts depth 65 & conflicting reuse type `W6`. -/
theorem neg_06_flex_reuse_depth_accept :
    fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType = true := by
  decide
