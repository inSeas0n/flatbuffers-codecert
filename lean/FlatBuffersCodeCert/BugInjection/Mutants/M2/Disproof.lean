import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Mutants.M2.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Mutants.M2

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.StringFlexVerifier

/-- Constructive refutation of Tier-1 `FlexStringTermSpec` for Mutant `M2`. -/
theorem buggy_not_safe : ¬ FlexStringTermSpec fbFlexStringTermMutant := by
  intro hSafe
  have h := hSafe m2BufLen m2StrOff m2StrLen m2_mutant_accepts
  have hbad : ¬ (m2StrLen + 1 < m2BufLen) := by decide
  exact hbad h.1

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem m2_bool_disproof :
    ¬ (∀ sl : Nat, (!(fbFlexStringTermMutant m2BufLen m2StrOff sl) || decide (sl + 1 < m2BufLen)) = true) :=
  disproof
    (fun sl : Nat => !(fbFlexStringTermMutant m2BufLen m2StrOff sl) || decide (sl + 1 < m2BufLen))
    m2StrLen
    rfl

end FlatBuffersCodeCert.BugInjection.Mutants.M2
