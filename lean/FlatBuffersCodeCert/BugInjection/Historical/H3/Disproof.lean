import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H3.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H3

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- Constructive refutation of Tier-1 `ComplexityCeilingSpec` for reverted `H3` (`VerifyComplexity`). -/
theorem buggy_not_safe :
    ¬ ComplexityCeilingSpec
        ComplexityState.depth ComplexityState.maxDepth
        ComplexityState.numTables ComplexityState.maxTables
        (fbComplexitySysReverted h3MaxDepth h3MaxTables) := by
  intro hSafe
  have h := hSafe h3St5 h3_reverted_reaches_breach
  exact Bool.noConfusion h.2.2

/-- Direct `ConstellationCore.BugCert.obsSys_buggy_refutes_safe_of_reach` refutation. -/
theorem h3_obs_disproof :
    ¬ (∀ st, ConstellationCore.Protocol.Reachable (fbComplexitySysReverted h3MaxDepth h3MaxTables) st → noViolation st) :=
  obsSys_buggy_refutes_safe_of_reach h3_reverted_reaches_breach rfl ConstellationCore.Protocol.ReachableFrom.refl

end FlatBuffersCodeCert.BugInjection.Historical.H3
