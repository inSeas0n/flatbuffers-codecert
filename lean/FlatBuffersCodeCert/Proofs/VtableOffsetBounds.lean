import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.Proofs.VtableOffsetBounds

open ConstellationCore.CertComb
open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Helper: `fbVerifyRange` implies strict length bound and no-overflow window containment. -/
theorem fbVerifyRange_sound (bufLen elem elemLen : Nat)
    (h : fbVerifyRange bufLen elem elemLen = true) :
    elemLen < bufLen ∧ elem + elemLen ≤ bufLen := by
  unfold fbVerifyRange at h
  have hlt : elemLen < bufLen := of_decide_eq_true (bool_and_left h)
  have hwin := sliceInBounds_sound elem elemLen bufLen (bool_and_right h)
  exact ⟨hlt, hwin.2.2⟩

/-- Helper: `fbVerifyAlign` implies positive power-of-two modulus and zero remainder. -/
theorem fbVerifyAlign_sound (elem align : Nat)
    (h : fbVerifyAlign elem align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧ elem % align = 0 := by
  unfold fbVerifyAlign at h
  exact ⟨isPow2Nat_sound align (bool_and_left h), of_decide_eq_true (bool_and_right h)⟩

/-- Arithmetic lemma: if `field` and `vsize` are both even and `field < vsize`, then `field + 2 ≤ vsize`. -/
theorem fb_even_lt_add_two_le (field vsize : Nat)
    (hf : field % 2 = 0) (hv : vsize % 2 = 0) (hlt : field < vsize) :
    field + 2 ≤ vsize := by
  have h1 : field + 1 ≤ vsize := hlt
  cases Nat.eq_or_lt_of_le h1 with
  | inl heq =>
    have hmod : (field + 1) % 2 = 1 := by
      rw [Nat.add_mod, hf]
    rw [heq] at hmod
    rw [hv] at hmod
    exact False.elim (Nat.noConfusion hmod)
  | inr hlt2 => exact hlt2

/-- `FB01` (`H1`, `PR #7018`/`#7438`/`Issue #8957`): Universal soundness of `fbVerifyVtableClean`
    against Tier-1 `VtableBoundsAlignSpec`. -/
theorem fbVerifyVtableClean_sound : VtableBoundsAlignSpec fbVerifyVtableClean := by
  intro bufLen vtableo vsize h
  unfold fbVerifyVtableClean at h
  have h3 := bool_and_left h
  have hfull := fbVerifyRange_sound bufLen vtableo vsize (bool_and_right h)
  have h2 := bool_and_left h3
  have heven : vsize % 2 = 0 := of_decide_eq_true (bool_and_right h3)
  have halign := (fbVerifyAlign_sound vtableo 2 (bool_and_left h2)).2
  refine ⟨halign, heven, hfull.1, hfull.2, ?_⟩
  intro field hfeven hflt
  have hle : field + 2 ≤ vsize := fb_even_lt_add_two_le field vsize hfeven heven hflt
  have hadd : vtableo + (field + 2) ≤ vtableo + vsize := Nat.add_le_add_left hle vtableo
  rw [Nat.add_assoc]
  exact Nat.le_trans hadd hfull.2

/-- `M1` soundness: `fbVerifyVtableAlignClean` satisfies Tier-1 `VtableAlignMutantSpec`. -/
theorem fbVerifyVtableAlignClean_sound : VtableAlignMutantSpec fbVerifyVtableAlignClean := by
  intro bufLen vtableo vsize h
  unfold fbVerifyVtableAlignClean fbVerifyVtableClean at h
  have h3 := bool_and_left h
  have hfull := fbVerifyRange_sound bufLen vtableo vsize (bool_and_right h)
  have h2 := bool_and_left h3
  have halign := (fbVerifyAlign_sound vtableo 2 (bool_and_left h2)).2
  have hhdr := fbVerifyRange_sound bufLen vtableo 2 (bool_and_right h2)
  exact ⟨halign, hhdr.2, hfull.2⟩

/-- Subwindow safety via `ConstellationCore.ByteSec.subwindow_safe`:
    every in-range vtable field `[field, field + 2)` inside a verified vtable stays in bounds. -/
theorem fbVtableField_subwindow_safe (bufLen vtableo vsize field : Nat)
    (hvt : sliceInBounds vtableo vsize bufLen = true)
    (hf : sliceInBounds field 2 vsize = true) :
    noOverflowWindow (vtableo + field) 2 bufLen :=
  sliceInBounds_sound (vtableo + field) 2 bufLen
    (subwindow_safe vtableo vsize bufLen field 2 hvt hf)

/-- Aligned vtable subwindow safety via `ConstellationCore.MemLayout.mmapSubrangeSafe_sound`. -/
theorem fbTableVtableSubwindowOk_sound (vtableo field bufLen : Nat)
    (h : fbTableVtableSubwindowOk vtableo field bufLen = true) :
    vtableo % 2 = 0 ∧ field % 2 = 0 ∧ noOverflowWindow (vtableo + field) 2 bufLen := by
  have hs := mmapSubrangeSafe_sound vtableo field 2 bufLen 2 h
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- Helper: structural `fbIntNonneg` implies `(0 : Int) ≤ x`. -/
theorem fbIntNonneg_sound (x : Int) (h : fbIntNonneg x = true) : (0 : Int) ≤ x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc _ => exact False.elim (Bool.noConfusion h)

/-- `FB02` (`H2`, `PR #7304`/`CVE-2026-116734` class): Universal soundness of
    `fbVerifyOffsetsClean` against Tier-1 `OffsetNoWrapSpec` (forbids underflow,
    self-loops, and 32-bit unsigned wrap-around). -/
theorem fbVerifyOffsetsClean_sound : OffsetNoWrapSpec fbVerifyOffsetsClean := by
  intro bufLen tableo soff start uoff hbuf _hstart h
  unfold fbVerifyOffsetsClean at h
  have h4 := bool_and_left h
  have htgt := fbVerifyRange_sound bufLen (start + uoff) 1 (bool_and_right h)
  have h3 := bool_and_left h4
  have huoffLt : uoff < FB_POW31 := of_decide_eq_true (bool_and_right h4)
  have h2 := bool_and_left h3
  have huoffPos : 0 < uoff := of_decide_eq_true (bool_and_right h3)
  have hnn : (0 : Int) ≤ Int.ofNat tableo - soff :=
    fbIntNonneg_sound (Int.ofNat tableo - soff) (bool_and_left h2)
  have hvtr := fbVerifyRange_sound bufLen (Int.ofNat tableo - soff).toNat 2 (bool_and_right h2)
  have hsumLtBuf : start + uoff < bufLen := htgt.2
  have hbufLtPow32 : bufLen < FB_POW32 :=
    Nat.lt_of_le_of_lt hbuf (by decide : FB_MAX_BUFFER_SIZE < FB_POW32)
  have hsumLtPow32 : start + uoff < FB_POW32 := Nat.lt_trans hsumLtBuf hbufLtPow32
  exact ⟨hnn, hvtr.2, huoffPos, huoffLt, hsumLtBuf, Nat.mod_eq_of_lt hsumLtPow32⟩

end FlatBuffersCodeCert.Proofs.VtableOffsetBounds
