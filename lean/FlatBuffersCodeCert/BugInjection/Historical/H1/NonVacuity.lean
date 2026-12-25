import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.BugInjection.Historical.H1.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H1

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Clean `v26.12.11` rejects `W1` while reverted `H1` accepts `W1`. -/
theorem h1_clean_rejects : fbVerifyVtableClean h1BufLen h1Vtableo h1Vsize = false := rfl

theorem h1_reverted_accepts : fbVerifyVtableReverted h1BufLen h1Vtableo h1Vsize = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h1_nonvacuous :
    fbVerifyVtableClean h1BufLen h1Vtableo h1Vsize = false ∧
    ¬ (fbVerifyVtableReverted h1BufLen h1Vtableo h1Vsize = false) ∧
    (fun t : Nat × Nat × Nat => fbVerifyVtableClean t.1 t.2.1 t.2.2) ≠
    (fun t : Nat × Nat × Nat => fbVerifyVtableReverted t.1 t.2.1 t.2.2) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun t : Nat × Nat × Nat => fbVerifyVtableClean t.1 t.2.1 t.2.2)
    (buggy := fun t : Nat × Nat × Nat => fbVerifyVtableReverted t.1 t.2.1 t.2.2)
    (h1BufLen, h1Vtableo, h1Vsize)
    h1_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H1
