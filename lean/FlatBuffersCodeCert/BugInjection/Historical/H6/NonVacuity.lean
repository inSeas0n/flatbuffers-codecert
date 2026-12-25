import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Historical.H6.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H6

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.StringFlexVerifier

theorem h6_clean_rejects :
    fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType = false := rfl

theorem h6_reverted_accepts :
    fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType = true := rfl

/-- Non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h6_nonvacuous :
    fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType = false ∧
    ¬ (fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff h6Depth h6NumVecs h6TrackerExisting h6PackedType = false) ∧
    (fun d : Nat => fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff d h6NumVecs h6TrackerExisting h6PackedType) ≠
    (fun d : Nat => fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff d h6NumVecs h6TrackerExisting h6PackedType) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun d : Nat => fbVerifyFlexClean h6BufLen h6Bw h6Type h6RefOff h6RelOff d h6NumVecs h6TrackerExisting h6PackedType)
    (buggy := fun d : Nat => fbVerifyFlexReverted h6BufLen h6Bw h6Type h6RefOff h6RelOff d h6NumVecs h6TrackerExisting h6PackedType)
    h6Depth h6_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H6
