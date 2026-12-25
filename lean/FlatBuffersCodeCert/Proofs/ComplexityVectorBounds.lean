import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.Proofs.VtableOffsetBounds

namespace FlatBuffersCodeCert.Proofs.ComplexityVectorBounds

open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.Proofs.VtableOffsetBounds

/-- Core invariant for `ComplexityState`: `depth ≤ maxDepth ∧ numTables ≤ maxTables`. -/
def fbComplexityCoreInv (s : ComplexityState) : Prop :=
  s.depth ≤ s.maxDepth ∧ s.numTables ≤ s.maxTables

/-- Helper: core invariant implies the violation observer `fbComplexityViol` is `false`. -/
theorem fbComplexityCoreInv_no_viol (s : ComplexityState) (h : fbComplexityCoreInv s) :
    fbComplexityViol s = false := by
  unfold fbComplexityViol
  have h1 : decide (s.maxDepth < s.depth) = false :=
    decide_eq_false (Nat.not_lt_of_ge h.1)
  have h2 : decide (s.maxTables < s.numTables) = false :=
    decide_eq_false (Nat.not_lt_of_ge h.2)
  rw [h1, h2]
  rfl

/-- `FB03` (`H3`, `VerifyComplexity` DAG/cycle ceiling): Universal soundness of
    `fbComplexitySysClean` against Tier-1 `ComplexityCeilingSpec` via
    `ConstellationCore.Protocol.inv_holds_all_reachable`. -/
theorem fbComplexitySysClean_sound (maxD maxT : Nat) :
    ComplexityCeilingSpec
      ComplexityState.depth ComplexityState.maxDepth
      ComplexityState.numTables ComplexityState.maxTables
      (fbComplexitySysClean maxD maxT) := by
  intro st hreach
  refine inv_holds_all_reachable (fbComplexitySysClean maxD maxT)
    (fun s => s.core.depth ≤ s.core.maxDepth ∧ s.core.numTables ≤ s.core.maxTables ∧ s.violated = false)
    ⟨?_, ?_⟩ st hreach
  · intro s hinit
    have hc := hinit.1
    have hcore : fbComplexityCoreInv s.core := by
      unfold fbComplexityCoreInv
      rw [hc.1, hc.2.1]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    have hv : s.violated = false := by
      rw [hinit.2]
      exact fbComplexityCoreInv_no_viol s.core hcore
    exact ⟨hcore.1, hcore.2, hv⟩
  · intro s1 s2 hinv hstep
    rcases s1 with ⟨c1, v1⟩
    rcases s2 with ⟨c2, v2⟩
    have hcore2 : fbComplexityCoreInv c2 := by
      cases hstep.1 with
      | enterTable hd ht => exact ⟨hd, ht⟩
      | endTable _ => exact ⟨Nat.le_trans (Nat.sub_le _ 1) hinv.1, hinv.2.1⟩
    have hv2 : v2 = false := by
      have hs : v2 = (v1 || fbComplexityViol c2) := hstep.2
      have hv1 : v1 = false := hinv.2.2
      rw [hs, hv1, fbComplexityCoreInv_no_viol c2 hcore2]
      rfl
    exact ⟨hcore2.1, hcore2.2, hv2⟩

/-- `FB03` monotonicity via `ConstellationCore.Protocol.epoch_mono_reachable`:
    `numTables` is strictly non-decreasing across every `VerifyComplexity`/`EndTable` transition. -/
theorem fbComplexitySysClean_tables_mono (maxD maxT : Nat)
    (s0 s1 : ObsState ComplexityState)
    (hr : ReachableFrom (fbComplexitySysClean maxD maxT) s0 s1) :
    s0.core.numTables ≤ s1.core.numTables := by
  refine epoch_mono_reachable (fbComplexitySysClean maxD maxT) (fun st => st.core.numTables) ?_ hr
  intro a b hstep
  rcases a with ⟨ac, av⟩
  rcases b with ⟨bc, bv⟩
  cases hstep.1 with
  | enterTable _ _ => exact Nat.le_succ _
  | endTable _ => exact Nat.le_refl _

/-- Executable complexity admission check soundness. -/
theorem fbCheckComplexityClean_sound (depth numTables maxDepth maxTables : Nat)
    (h : fbCheckComplexityClean depth numTables maxDepth maxTables = true) :
    depth + 1 ≤ maxDepth ∧ numTables + 1 ≤ maxTables := by
  unfold fbCheckComplexityClean at h
  exact ⟨of_decide_eq_true (bool_and_left h), of_decide_eq_true (bool_and_right h)⟩

/-- Helper: strict quotient bound `a < cap / b` with `0 < b` implies `a * b < cap`. -/
theorem fb_mul_lt_of_lt_div (a b cap : Nat) (hb : 0 < b) (hlt : a < cap / b) :
    a * b < cap := by
  have h1 : a + 1 ≤ cap / b := hlt
  have h2 : (a + 1) * b ≤ (cap / b) * b := Nat.mul_le_mul_right b h1
  have h3 : (cap / b) * b ≤ cap := Nat.div_mul_le_self cap b
  have h4 : a * b + b ≤ cap := by
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.le_trans h2 h3
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h4

/-- `FB04` (`H4`, `PR #7304`/`#7490`/`#9081` class): Universal soundness of
    `fbVerifyVectorClean` against Tier-1 `VectorMulBoundsSpec` via strict quotient bound
    `fb_mul_lt_of_lt_div` (matching `verifier.h:157` `size < opts_.max_size / elem_size`). -/
theorem fbVerifyVectorClean_sound : VectorMulBoundsSpec fbVerifyVectorClean := by
  intro bufLen maxSize vecOff vecLen elemSize hbuf hmax h
  unfold fbVerifyVectorClean at h
  have h5 := bool_and_left h
  have hrng := fbVerifyRange_sound bufLen vecOff (4 + vecLen * elemSize) (bool_and_right h)
  have h4 := bool_and_left h5
  have h3 := bool_and_left h4
  have hdiv : vecLen < maxSize / elemSize := of_decide_eq_true (bool_and_right h4)
  have h2 := bool_and_left h3
  have h1 := bool_and_left h2
  have hepos : 0 < elemSize := of_decide_eq_true h1
  have hmulLt : vecLen * elemSize < maxSize := fb_mul_lt_of_lt_div vecLen elemSize maxSize hepos hdiv
  have hbyteLtPow32 : 4 + vecLen * elemSize < FB_POW32 := by
    have hltMax : 4 + vecLen * elemSize < maxSize := Nat.lt_of_lt_of_le hrng.1 hbuf
    exact Nat.lt_trans hltMax (Nat.lt_of_le_of_lt hmax (by decide : FB_MAX_BUFFER_SIZE < FB_POW32))
  exact ⟨hepos, hmulLt, hrng.1, hrng.2, Nat.mod_eq_of_lt hbyteLtPow32⟩

end FlatBuffersCodeCert.Proofs.ComplexityVectorBounds
