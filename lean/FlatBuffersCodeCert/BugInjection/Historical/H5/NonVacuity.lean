import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.BugInjection.Historical.H5.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H5

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.StringFlexVerifier

theorem h5_str_clean_rejects : fbVerifyStringClean h5BufLen h5StrOff h5StrLen h5TermByte = false := rfl
theorem h5_str_reverted_accepts : fbVerifyStringReverted h5BufLen h5StrOff h5StrLen h5TermByte = true := rfl

theorem h5_key_clean_rejects : fbVerifyKeyClean h5KeyBytes = false := rfl
theorem h5_key_reverted_accepts : fbVerifyKeyReverted h5KeyBytes = true := rfl

/-- Non-vacuity separation on both Clause 1 (`VerifyString`) and Clause 2 (`VerifyKey`). -/
theorem h5_nonvacuous :
    (fun t : Nat × Nat × Nat × Nat => fbVerifyStringClean t.1 t.2.1 t.2.2.1 t.2.2.2) ≠
    (fun t : Nat × Nat × Nat × Nat => fbVerifyStringReverted t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    fbVerifyKeyClean ≠ fbVerifyKeyReverted :=
  ⟨(nonvacuous (P := fun b : Bool => b = false) (h5BufLen, h5StrOff, h5StrLen, h5TermByte)
      h5_str_clean_rejects (by decide)).2.2,
   (nonvacuous (P := fun b : Bool => b = false) h5KeyBytes
      h5_key_clean_rejects (by decide)).2.2⟩

end FlatBuffersCodeCert.BugInjection.Historical.H5
