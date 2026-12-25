import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H2.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H2

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Constructive refutation of Tier-1 `OffsetNoWrapSpec` for reverted `H2` (`PR #7304`). -/
theorem buggy_not_safe : ¬ OffsetNoWrapSpec fbVerifyOffsetsReverted := by
  intro hSafe
  have h := hSafe h2BufLen h2Tableo h2Soff h2Start h2Uoff (by decide) (by decide) h2_reverted_accepts
  have hbad : ¬ (h2Uoff < FB_POW31) := by decide
  exact hbad h.2.2.2.1

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h2_bool_disproof :
    ¬ (∀ u : Nat, (!(fbVerifyOffsetsReverted h2BufLen h2Tableo h2Soff h2Start u) || decide (u < FB_POW31)) = true) :=
  disproof
    (fun u : Nat => !(fbVerifyOffsetsReverted h2BufLen h2Tableo h2Soff h2Start u) || decide (u < FB_POW31))
    h2Uoff
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H2
