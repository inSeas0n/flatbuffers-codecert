import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H7.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H7

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- Constructive refutation of Tier-1 `RootPrefixSpec` for reverted `H7` (Clause 1: size-prefix OOB). -/
theorem buggy_not_safe : ¬ RootPrefixSpec fbVerifyRootReverted := by
  intro hSafe
  have h := hSafe h7BufLenPrefix true h7PrefixVal false h7RootOffPrefix h7_prefix_reverted_accepts
  cases h.2.2.2 with
  | inl hfalse => exact Bool.noConfusion hfalse.1
  | inr htrue =>
    have hbad : ¬ (h7PrefixVal + 4 ≤ h7BufLenPrefix) := by decide
    exact hbad htrue.2.1

/-- Second-clause refutation: sub-min-size 10-byte buffer bypasses `FLATBUFFERS_MIN_BUFFER_SIZE (12)`. -/
theorem h7_clause2_minsize_refuted :
    fbVerifyRootReverted h7BufLenShort false 0 false h7RootOffShort = true ∧
    ¬ (12 ≤ h7BufLenShort) :=
  ⟨h7_short_reverted_accepts, by decide⟩

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h7_bool_disproof :
    ¬ (∀ p : Nat,
        (!(fbVerifyRootReverted h7BufLenPrefix true p false h7RootOffPrefix) ||
         decide (p + 4 ≤ h7BufLenPrefix)) = true) :=
  disproof
    (fun p : Nat =>
      !(fbVerifyRootReverted h7BufLenPrefix true p false h7RootOffPrefix) ||
      decide (p + 4 ≤ h7BufLenPrefix))
    h7PrefixVal
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H7
