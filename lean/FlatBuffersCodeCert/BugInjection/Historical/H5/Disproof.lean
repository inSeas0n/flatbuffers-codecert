import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H5.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H5

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.StringFlexVerifier

/-- Constructive refutation of Tier-1 `NulStringKeySpec` for reverted `H5` Clause 1 (`VerifyString`). -/
theorem buggy_not_safe : ¬ NulStringKeySpec fbVerifyStringReverted fbVerifyKeyReverted := by
  intro hSafe
  have h := hSafe.1 h5BufLen h5StrOff h5StrLen h5TermByte h5_str_reverted_accepts
  have hbad : ¬ (h5TermByte = 0) := by decide
  exact hbad h.2

/-- Independent second-clause refutation on `PR #9072` (`flexbuffers::VerifyKey` logic inversion). -/
theorem h5_clause2_key_not_safe : ¬ NulStringKeySpec fbVerifyStringClean fbVerifyKeyReverted := by
  intro hSafe
  have hmem : 0 ∈ h5KeyBytes := hSafe.2 h5KeyBytes h5_key_reverted_accepts
  cases hmem with
  | tail _ h1 =>
    cases h1 with
    | tail _ h2 =>
      cases h2 with
      | tail _ h3 => cases h3

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h5_bool_disproof :
    ¬ (∀ bs : List Nat, (!(fbVerifyKeyReverted bs) || fbVerifyKeyClean bs) = true) :=
  disproof (fun bs : List Nat => !(fbVerifyKeyReverted bs) || fbVerifyKeyClean bs) h5KeyBytes rfl

end FlatBuffersCodeCert.BugInjection.Historical.H5
