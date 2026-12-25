import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.BugInjection.Historical.H4.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H4

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- Clean `v26.12.11` rejects `W4` while reverted `H4` accepts `W4` via 32-bit `byte_size` wrap-around. -/
theorem h4_clean_rejects : fbVerifyVectorClean h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize = false := rfl

theorem h4_reverted_accepts : fbVerifyVectorReverted h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h4_nonvacuous :
    fbVerifyVectorClean h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize = false ∧
    ¬ (fbVerifyVectorReverted h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize = false) ∧
    (fun t : Nat × Nat × Nat × Nat × Nat => fbVerifyVectorClean t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ≠
    (fun t : Nat × Nat × Nat × Nat × Nat => fbVerifyVectorReverted t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun t : Nat × Nat × Nat × Nat × Nat => fbVerifyVectorClean t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (buggy := fun t : Nat × Nat × Nat × Nat × Nat => fbVerifyVectorReverted t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (h4BufLen, h4MaxSize, h4VecOff, h4VecLen, h4ElemSize)
    h4_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H4
