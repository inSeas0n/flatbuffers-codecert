import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.RootPrefixBuilder
import FlatBuffersCodeCert.BugInjection.Historical.H7.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H7

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

theorem h7_prefix_clean_rejects :
    fbVerifyRootClean h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix = false := rfl
theorem h7_prefix_reverted_accepts :
    fbVerifyRootReverted h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix = true := rfl

theorem h7_short_clean_rejects :
    fbVerifyRootClean h7BufLenShort false 0 false h7RootOffShort = false := rfl
theorem h7_short_reverted_accepts :
    fbVerifyRootReverted h7BufLenShort false 0 false h7RootOffShort = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h7_nonvacuous :
    fbVerifyRootClean h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix = false ∧
    ¬ (fbVerifyRootReverted h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix = false) ∧
    (fun p : Nat => fbVerifyRootClean h7BufLenPrefix true p false h7RootOffPrefix) ≠
    (fun p : Nat => fbVerifyRootReverted h7BufLenPrefix true p false h7RootOffPrefix) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun p : Nat => fbVerifyRootClean h7BufLenPrefix true p false h7RootOffPrefix)
    (buggy := fun p : Nat => fbVerifyRootReverted h7BufLenPrefix true p false h7RootOffPrefix)
    h7PrefixVal h7_prefix_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H7
