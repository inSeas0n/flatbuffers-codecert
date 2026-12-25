import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.BugInjection.Historical.H3.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H3

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- Reverted `H3` operationally reaches `h3St5` (`numTables = 3 > maxTables = 2`, `violated = true`). -/
theorem h3_reverted_reaches_breach :
    Reachable (fbComplexitySysReverted h3MaxDepth h3MaxTables) h3St5 := by
  have r0 : Reachable (fbComplexitySysReverted 64 2) h3St0 :=
    Reachable.init ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have r1 : Reachable (fbComplexitySysReverted 64 2) h3St1 :=
    Reachable.step r0 ⟨fbComplexityStepReverted.enterTable h3St0.core (by decide), rfl⟩
  have r2 : Reachable (fbComplexitySysReverted 64 2) h3St2 :=
    Reachable.step r1 ⟨fbComplexityStepReverted.endTable h3St1.core (by decide), rfl⟩
  have r3 : Reachable (fbComplexitySysReverted 64 2) h3St3 :=
    Reachable.step r2 ⟨fbComplexityStepReverted.enterTable h3St2.core (by decide), rfl⟩
  have r4 : Reachable (fbComplexitySysReverted 64 2) h3St4 :=
    Reachable.step r3 ⟨fbComplexityStepReverted.endTable h3St3.core (by decide), rfl⟩
  exact Reachable.step r4 ⟨fbComplexityStepReverted.enterTable h3St4.core (by decide), rfl⟩

/-- Constructive non-vacuity separation on executable admission check via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h3_nonvacuous :
    fbCheckComplexityClean 0 2 64 2 = false ∧
    ¬ (fbCheckComplexityReverted 0 2 64 2 = false) ∧
    (fun t : Nat × Nat × Nat × Nat => fbCheckComplexityClean t.1 t.2.1 t.2.2.1 t.2.2.2) ≠
    (fun t : Nat × Nat × Nat × Nat => fbCheckComplexityReverted t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  nonvacuous (P := fun b : Bool => b = false)
    (clean := fun t : Nat × Nat × Nat × Nat => fbCheckComplexityClean t.1 t.2.1 t.2.2.1 t.2.2.2)
    (buggy := fun t : Nat × Nat × Nat × Nat => fbCheckComplexityReverted t.1 t.2.1 t.2.2.1 t.2.2.2)
    (0, 2, 64, 2) rfl (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H3
