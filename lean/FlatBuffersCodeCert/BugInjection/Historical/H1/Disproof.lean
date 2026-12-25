import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H1.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H1

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Constructive refutation of Tier-1 `VtableBoundsAlignSpec` for reverted `H1` (`PR #7018`/`#7438`). -/
theorem buggy_not_safe : ¬ VtableBoundsAlignSpec fbVerifyVtableReverted := by
  intro hSafe
  have h := hSafe h1BufLen h1Vtableo h1Vsize h1_reverted_accepts
  have hbad : ¬ (h1Vtableo + h1Vsize ≤ h1BufLen) := by decide
  exact hbad h.2.2.2.1

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h1_bool_disproof :
    ¬ (∀ t : Nat × Nat × Nat,
        (!(fbVerifyVtableReverted t.1 t.2.1 t.2.2) || decide (t.2.1 + t.2.2 ≤ t.1)) = true) :=
  disproof
    (fun t : Nat × Nat × Nat =>
      !(fbVerifyVtableReverted t.1 t.2.1 t.2.2) || decide (t.2.1 + t.2.2 ≤ t.1))
    (h1BufLen, h1Vtableo, h1Vsize)
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H1
