import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.BugInjection.Mutants.M1.Witness

namespace FlatBuffersCodeCert.BugInjection.Mutants.M1

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

theorem m1_clean_rejects : fbVerifyVtableAlignClean m1BufLen m1Vtableo m1Vsize = false := rfl
theorem m1_mutant_accepts : fbVerifyVtableAlignMutant m1BufLen m1Vtableo m1Vsize = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem m1_nonvacuous :
    fbVerifyVtableAlignClean m1BufLen m1Vtableo m1Vsize = false ∧
    ¬ (fbVerifyVtableAlignMutant m1BufLen m1Vtableo m1Vsize = false) ∧
    (fun vt : Nat => fbVerifyVtableAlignClean m1BufLen vt m1Vsize) ≠
    (fun vt : Nat => fbVerifyVtableAlignMutant m1BufLen vt m1Vsize) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun vt : Nat => fbVerifyVtableAlignClean m1BufLen vt m1Vsize)
    (buggy := fun vt : Nat => fbVerifyVtableAlignMutant m1BufLen vt m1Vsize)
    m1Vtableo m1_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Mutants.M1
