import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.BugInjection.Historical.H2.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H2

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Clean `v26.12.11` rejects `W2` while reverted `H2` accepts `W2` via 32-bit wrap-around. -/
theorem h2_clean_rejects : fbVerifyOffsetsClean h2BufLen h2Tableo h2Soff h2Start h2Uoff = false := rfl

theorem h2_reverted_accepts : fbVerifyOffsetsReverted h2BufLen h2Tableo h2Soff h2Start h2Uoff = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h2_nonvacuous :
    fbVerifyOffsetsClean h2BufLen h2Tableo h2Soff h2Start h2Uoff = false ∧
    ¬ (fbVerifyOffsetsReverted h2BufLen h2Tableo h2Soff h2Start h2Uoff = false) ∧
    (fun t : Nat × Nat × Int × Nat × Nat => fbVerifyOffsetsClean t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ≠
    (fun t : Nat × Nat × Int × Nat × Nat => fbVerifyOffsetsReverted t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun t : Nat × Nat × Int × Nat × Nat => fbVerifyOffsetsClean t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (buggy := fun t : Nat × Nat × Int × Nat × Nat => fbVerifyOffsetsReverted t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (h2BufLen, h2Tableo, h2Soff, h2Start, h2Uoff)
    h2_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H2
