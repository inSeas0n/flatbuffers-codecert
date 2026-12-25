import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.BugInjection.Historical.H8.NonVacuity

namespace FlatBuffersCodeCert.BugInjection.Historical.H8

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- Constructive refutation of Tier-1 `BuilderHeadroomSpec` for reverted `H8` (Clause 1: scratch collision). -/
theorem buggy_not_safe : ¬ BuilderHeadroomSpec fbBuilderAllocReverted fbBuilderFinishSysReverted := by
  intro hSafe
  have h := hSafe.1 h8OldRes h8OldSize h8OldScratch h8ReqLen h8MinAlign h8InitSize h8Align
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : ¬ (56 + 16 ≤ 64) := by decide
  exact hbad h.2.1

/-- Second-clause operational refutation: reverted double-Finish violates `obsSys` safety. -/
theorem h8_clause2_double_finish_not_safe :
    ¬ (∀ st, ConstellationCore.Protocol.Reachable fbBuilderFinishSysReverted st → noViolation st) :=
  obsSys_buggy_refutes_safe_of_reach h8_reverted_reaches_double_finish rfl ConstellationCore.Protocol.ReachableFrom.refl

/-- Boolean headroom refutation via `ConstellationCore.BugCert.disproof`. -/
theorem h8_bool_disproof :
    ¬ (∀ req : Nat,
        decide ((fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).2.1 + h8OldScratch ≤
                (fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1) = true) :=
  disproof
    (fun req : Nat =>
      decide ((fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).2.1 + h8OldScratch ≤
              (fbBuilderAllocReverted h8OldRes h8OldSize h8OldScratch req h8MinAlign h8InitSize h8Align).1))
    h8ReqLen
    rfl

end FlatBuffersCodeCert.BugInjection.Historical.H8
