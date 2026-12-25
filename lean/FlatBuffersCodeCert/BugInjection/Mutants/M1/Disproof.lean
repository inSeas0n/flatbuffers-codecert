import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Mutants.M1.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Mutants.M1

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Constructive refutation of Tier-1 `VtableAlignMutantSpec` for Mutant `M1`. -/
theorem buggy_not_safe : ¬ VtableAlignMutantSpec fbVerifyVtableAlignMutant := by
  intro hSafe
  have h := hSafe m1BufLen m1Vtableo m1Vsize m1_mutant_accepts
  have hbad : ¬ (m1Vtableo % 2 = 0) := by decide
  exact hbad h.1

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem m1_bool_disproof :
    ¬ (∀ vt : Nat, (!(fbVerifyVtableAlignMutant m1BufLen vt m1Vsize) || decide (vt % 2 = 0)) = true) :=
  disproof
    (fun vt : Nat => !(fbVerifyVtableAlignMutant m1BufLen vt m1Vsize) || decide (vt % 2 = 0))
    m1Vtableo
    rfl

end FlatBuffersCodeCert.BugInjection.Mutants.M1
