import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.RootPrefixBuilder
import FlatBuffersCodeCert.BugInjection.Historical.H8.Witness

namespace FlatBuffersCodeCert.BugInjection.Historical.H8

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- Clean `fbBuilderAllocClean` reallocates to `newRes = 96 >= 72`, whereas reverted stays at `64 < 72`. -/
theorem h8_clean_new_res :
    (fbBuilderAllocClean h8OldRes h8OldSize h8OldScratch h8ReqLen h8MinAlign h8InitSize h8Align).1 = 96 := rfl

theorem h8_reverted_new_res :
    (fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch h8ReqLen h8MinAlign h8InitSize h8Align).1 = 64 := rfl

/-- Operational reachability of double-Finish violation in `fbBuilderFinishSysReverted`. -/
theorem h8_reverted_reaches_double_finish :
    Reachable fbBuilderFinishSysReverted h8Fin2 := by
  have r0 : Reachable fbBuilderFinishSysReverted h8Fin0 :=
    Reachable.init ⟨⟨rfl, rfl⟩, rfl⟩
  have r1 : Reachable fbBuilderFinishSysReverted h8Fin1 :=
    Reachable.step r0 ⟨fbBuilderFinishStepReverted.finishAny h8Fin0.core, rfl⟩
  exact Reachable.step r1 ⟨fbBuilderFinishStepReverted.finishAny h8Fin1.core, rfl⟩

/-- Non-vacuity separation via `ConstellationCore.BugCert.nonvacuous`. -/
theorem h8_nonvacuous :
    (fbBuilderAllocClean h8OldRes h8OldSize h8OldScratch h8ReqLen h8MinAlign h8InitSize h8Align).1 = 96 ∧
    ¬ ((fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch h8ReqLen h8MinAlign h8InitSize h8Align).1 = 96) ∧
    (fun req : Nat => (fbBuilderAllocClean h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1) ≠
    (fun req : Nat => (fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1) :=
  nonvacuous (P := fun n : Nat => n = 96)
    (clean := fun req : Nat => (fbBuilderAllocClean h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1)
    (buggy := fun req : Nat => (fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1)
    h8ReqLen h8_clean_new_res (by decide)

end FlatBuffersCodeCert.BugInjection.Historical.H8
