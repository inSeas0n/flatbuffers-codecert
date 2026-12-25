import FlatBuffersCodeCert.Spec.RootPrefixBuilder
import FlatBuffersCodeCert.BugInjection.Historical.H7.Witness

open FlatBuffersCodeCert.Spec.RootPrefixBuilder
open FlatBuffersCodeCert.BugInjection.Historical.H7

/-- Negative control 7 (MUST FAIL): falsely claims clean `fbVerifyRootClean` accepts OOB size-prefix `W7`. -/
theorem neg_07_root_prefix_oob_accept :
    fbVerifyRootClean h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix = true := by
  decide
