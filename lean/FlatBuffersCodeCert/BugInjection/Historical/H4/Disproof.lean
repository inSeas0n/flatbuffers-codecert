import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H4.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H4

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- Constructive refutation of Tier-1 `VectorMulBoundsSpec` for reverted `H4` (`PR #7304`/`#7490`). -/
theorem buggy_not_safe : ¬ VectorMulBoundsSpec fbVerifyVectorReverted := by
  intro hSafe
  have h := hSafe h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize (by decide) (by decide) h4_reverted_accepts
  have hbad : ¬ (h4VecLen * h4ElemSize < h4MaxSize) := by decide
  exact hbad h.2.1

/-- Boolean safety refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h4_bool_disproof :
    ¬ (∀ vl : Nat,
        (!(fbVerifyVectorReverted h4BufLen h4MaxSize h4VecOff vl h4ElemSize) ||
         decide (vl * h4ElemSize < h4MaxSize)) = true) :=
  disproof
    (fun vl : Nat =>
      !(fbVerifyVectorReverted h4BufLen h4MaxSize h4VecOff vl h4ElemSize) ||
      decide (vl * h4ElemSize < h4MaxSize))
    h4VecLen
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H4
