import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.Spec.RootPrefixBuilder
import FlatBuffersCodeCert.Proofs.VtableOffsetBounds

namespace FlatBuffersCodeCert.Proofs.RootPrefixBuilder

open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.RootPrefixBuilder
open FlatBuffersCodeCert.Proofs.VtableOffsetBounds

/-- `FB07` (`H7`, `PR #7440`/`#7957`/`#9196` class): Universal soundness of `fbVerifyRootClean`
    against Tier-1 `RootPrefixSpec`. -/
theorem fbVerifyRootClean_sound : RootPrefixSpec fbVerifyRootClean := by
  intro bufLen sizePrefixed prefixVal hasIdent rootOff h
  unfold fbVerifyRootClean at h
  cases sizePrefixed with
  | false =>
    have h5 := bool_and_left h
    have htgt := fbVerifyRange_sound bufLen rootOff 1 (bool_and_right h)
    have h4 := bool_and_left h5
    have hrootLt : rootOff < FB_POW31 := of_decide_eq_true (bool_and_right h5)
    have h3 := bool_and_left h4
    have hrootPos : 0 < rootOff := of_decide_eq_true (bool_and_right h4)
    have h2 := bool_and_left h3
    have hmin : 12 ≤ bufLen := of_decide_eq_true (bool_and_left h2)
    have hid : hasIdent = true → 8 ≤ bufLen := by
      intro _
      exact Nat.le_trans (by decide : 8 ≤ 12) hmin
    exact ⟨hmin, hrootPos, hrootLt, Or.inl ⟨rfl, htgt.2, hid⟩⟩
  | true =>
    have h7 := bool_and_left h
    have htgt := fbVerifyRange_sound bufLen (4 + rootOff) 1 (bool_and_right h)
    have h6 := bool_and_left h7
    have hrootLt : rootOff < FB_POW31 := of_decide_eq_true (bool_and_right h7)
    have h5 := bool_and_left h6
    have hrootPos : 0 < rootOff := of_decide_eq_true (bool_and_right h6)
    have h4 := bool_and_left h5
    have h3 := bool_and_left h4
    have hpref : prefixVal + 4 ≤ bufLen := of_decide_eq_true (bool_and_right h3)
    have h2 := bool_and_left h3
    have h12 : 12 ≤ bufLen := of_decide_eq_true (bool_and_left h2)
    have hid : hasIdent = true → 12 ≤ bufLen := fun _ => h12
    exact ⟨h12, hrootPos, hrootLt, Or.inr ⟨rfl, hpref, htgt.2, hid⟩⟩

/-- Prefix/body partition safety via `ConstellationCore.ByteSec.prefix_suffix_partition_safe`:
    splitting a verified size-prefixed buffer at byte `4` keeps both prefix `[0,4)` and
    body `[4, bufLen)` inside `bufLen`. -/
theorem fbSizePrefix_partition_safe (bufLen : Nat) (h12 : 12 ≤ bufLen) :
    sliceInBounds 0 4 bufLen = true ∧ sliceInBounds 4 (bufLen - 4) bufLen = true := by
  have hfull : sliceInBounds 0 bufLen bufLen = true := by
    unfold sliceInBounds
    rw [Nat.zero_add]
    exact decide_eq_true (Nat.le_refl bufLen)
  have h4le : 4 ≤ bufLen := Nat.le_trans (by decide : 4 ≤ 12) h12
  have hp := prefix_suffix_partition_safe 0 bufLen bufLen 4 hfull h4le
  rw [Nat.zero_add] at hp
  exact hp

/-- Single-Finish reachability safety via `ConstellationCore.BugCert.obsSys_clean_safe`. -/
theorem fbBuilderFinishSysClean_safe :
    ∀ st : ObsState BuilderFinishState, Reachable fbBuilderFinishSysClean st → st.violated = false := by
  refine obsSys_clean_safe ?_ ?_
  · intro s hinit
    unfold fbBuilderFinishViol
    rw [hinit.2]
    rfl
  · intro s1 s2 hstep
    cases hstep with
    | finishOnce _ _ => rfl
    | clear => rfl

/-- Helper: `fbBuilderGrowth` is always `≥ reqLen`. -/
theorem fbBuilderGrowth_ge_req (oldRes reqLen initSize : Nat) :
    reqLen ≤ fbBuilderGrowth oldRes reqLen initSize := by
  unfold fbBuilderGrowth
  dsimp only
  cases hb : decide ((match oldRes with | 0 => initSize | _ + 1 => oldRes / 2) ≤ reqLen) with
  | true => exact Nat.le_refl reqLen
  | false => exact Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false hb))

/-- Helper: `PreAlign` padding produces an exact multiple of `align` via `MemLayout.alignPad_ge_and_aligned`. -/
theorem fbPreAlign_mod_zero (newSize align : Nat) (ha : 0 < align) :
    (newSize + (alignPad newSize align - newSize)) % align = 0 := by
  have hga := alignPad_ge_and_aligned newSize align ha
  rw [Nat.add_sub_of_le hga.1]
  exact hga.2

/-- `FB08` (`H8`, `e5fc3b16`/`PR #7883`/`#8591`): Universal soundness of `fbBuilderAllocClean`
    and `fbBuilderFinishSysClean` against Tier-1 `BuilderHeadroomSpec`, consuming
    `ConstellationCore.MemLayout.alignPad_ge_and_aligned`. -/
theorem fbBuilderHeadroomClean_sound :
    BuilderHeadroomSpec fbBuilderAllocClean fbBuilderFinishSysClean := by
  refine ⟨?_, fbBuilderFinishSysClean_safe⟩
  intro oldRes oldSize oldScratch reqLen minAlign initSize align hinv hmin _hinit ha _hreq
  unfold fbBuilderAllocClean
  dsimp only
  have hpad : (oldSize + reqLen + (alignPad (oldSize + reqLen) align - (oldSize + reqLen))) % align = 0 :=
    fbPreAlign_mod_zero (oldSize + reqLen) align ha
  cases hgrow : decide (oldRes - (oldSize + oldScratch) < reqLen) with
  | true =>
    have hgr : reqLen ≤ fbBuilderGrowth oldRes reqLen initSize :=
      fbBuilderGrowth_ge_req oldRes reqLen initSize
    have hpadGe : oldRes + fbBuilderGrowth oldRes reqLen initSize ≤
        alignPad (oldRes + fbBuilderGrowth oldRes reqLen initSize) minAlign :=
      alignPad_ge_self _ minAlign hmin
    have hmono : oldRes ≤ alignPad (oldRes + fbBuilderGrowth oldRes reqLen initSize) minAlign :=
      Nat.le_trans (Nat.le_add_right oldRes _) hpadGe
    have hsumLe : oldSize + reqLen + oldScratch ≤ oldRes + reqLen := by
      have hcomm : oldSize + reqLen + oldScratch = (oldSize + oldScratch) + reqLen := by
        rw [Nat.add_right_comm]
      rw [hcomm]
      exact Nat.add_le_add_right hinv reqLen
    have hfits : oldSize + reqLen + oldScratch ≤
        alignPad (oldRes + fbBuilderGrowth oldRes reqLen initSize) minAlign :=
      Nat.le_trans hsumLe (Nat.le_trans (Nat.add_le_add_left hgr oldRes) hpadGe)
    exact ⟨hmono, hfits, hpad⟩
  | false =>
    have hge : reqLen ≤ oldRes - (oldSize + oldScratch) :=
      Nat.le_of_not_lt (of_decide_eq_false hgrow)
    have hfits : oldSize + reqLen + oldScratch ≤ oldRes := by
      have hcomm : oldSize + reqLen + oldScratch = (oldSize + oldScratch) + reqLen := by
        rw [Nat.add_right_comm]
      rw [hcomm]
      have hsub := Nat.add_le_add_left hge (oldSize + oldScratch)
      rw [Nat.add_sub_of_le hinv] at hsub
      exact hsub
    exact ⟨Nat.le_refl oldRes, hfits, hpad⟩

/-- Adjacent aligned data/scratch span disjointness via
    `ConstellationCore.MemLayout.adjacent_aligned_spans_disjoint`. -/
theorem fbBuilder_aligned_spans_disjoint (off len align : Nat) (hpos : 0 < align) :
    spansDisjoint off len (off + alignPad len align) :=
  adjacent_aligned_spans_disjoint off len align hpos

/-- Monotonicity of aligned capacity growth via `ConstellationCore.MemLayout.alignPad_mono`. -/
theorem fbBuilder_reserved_align_mono {r1 r2 minAlign : Nat}
    (hpos : 0 < minAlign) (hle : r1 ≤ r2) :
    alignPad r1 minAlign ≤ alignPad r2 minAlign :=
  alignPad_mono hpos hle

end FlatBuffersCodeCert.Proofs.RootPrefixBuilder
