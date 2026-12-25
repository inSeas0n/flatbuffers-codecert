import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Mutants.M2.Witness

namespace FlatBuffersCodeCert.BugInjection.Mutants.M2

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.StringFlexVerifier

theorem m2_clean_rejects : fbFlexStringTermClean m2BufLen m2StrOff m2StrLen = false := rfl
theorem m2_mutant_accepts : fbFlexStringTermMutant m2BufLen m2StrOff m2StrLen = true := rfl

/-- Constructive non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem m2_nonvacuous :
    fbFlexStringTermClean m2BufLen m2StrOff m2StrLen = false ∧
    ¬ (fbFlexStringTermMutant m2BufLen m2StrOff m2StrLen = false) ∧
    (fun sl : Nat => fbFlexStringTermClean m2BufLen m2StrOff sl) ≠
    (fun sl : Nat => fbFlexStringTermMutant m2BufLen m2StrOff sl) :=
  nonvacuous (P := fun b : Bool => b = false) m2StrLen m2_clean_rejects (by decide)

end FlatBuffersCodeCert.BugInjection.Mutants.M2
