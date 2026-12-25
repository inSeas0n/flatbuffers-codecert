import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H6.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H6

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.StringFlexVerifier

/-- Constructive refutation of Tier-1 `FlexVerifierSpec` for reverted `H6` (Clause 1: depth > 64). -/
theorem buggy_not_safe : ¬ FlexVerifierSpec fbVerifyFlexReverted := by
  intro hSafe
  have h := hSafe h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType h6_reverted_accepts
  have hbad : ¬ (h6Depth ≤ 64) := by decide
  exact hbad h.2.2.2.2.2.2.2.2.1

/-- Second-clause refutation strictly on `reuse_tracker_` conflicting type (`depth = 2 ≤ 64`). -/
theorem h6_clause2_reuse_conflict :
    fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff 2 h6NumVecs h6TrackerExisting h6PackedType = true ∧
    fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff 2 h6NumVecs h6TrackerExisting h6PackedType = false :=
  ⟨rfl, rfl⟩

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h6_bool_disproof :
    ¬ (∀ trk : Nat,
        (!(fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff 2 h6NumVecs trk h6PackedType) ||
         (decide (trk = 0) || decide (trk = h6PackedType))) = true) :=
  disproof
    (fun trk : Nat =>
      !(fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff 2 h6NumVecs trk h6PackedType) ||
      (decide (trk = 0) || decide (trk = h6PackedType)))
    h6TrackerExisting
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H6
