import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.Proofs.VtableOffsetBounds

namespace FlatBuffersCodeCert.Proofs.StringFlexVerifier

open ConstellationCore.CertComb
open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.Proofs.VtableOffsetBounds

/-- Helper: `ByteSec.isNullByte b = true` iff `b = 0`. -/
theorem fbIsNullByte_eq_zero (b : Nat) (h : isNullByte b = true) : b = 0 :=
  of_decide_eq_true h

/-- Structural soundness of post-`PR #9072` FlexBuffers `VerifyKey` NUL-byte scanner. -/
theorem fbVerifyKeyClean_sound : ∀ bs : List Nat, fbVerifyKeyClean bs = true → 0 ∈ bs
  | [], h => False.elim (Bool.noConfusion h)
  | b :: rest, h => by
    unfold fbVerifyKeyClean at h
    cases hb : isNullByte b with
    | true =>
      have h0 : b = 0 := fbIsNullByte_eq_zero b hb
      rw [h0]
      exact List.Mem.head rest
    | false =>
      rw [hb] at h
      exact List.Mem.tail b (fbVerifyKeyClean_sound rest h)

/-- `FB05` (`H5`, `PR #9072`/`#7438`): Universal soundness of `fbVerifyStringClean` and
    `fbVerifyKeyClean` against Tier-1 `NulStringKeySpec`. -/
theorem fbNulStringKeyClean_sound : NulStringKeySpec fbVerifyStringClean fbVerifyKeyClean := by
  refine ⟨?_, fbVerifyKeyClean_sound⟩
  intro bufLen strOff strLen termByte h
  unfold fbVerifyStringClean at h
  have h3 := bool_and_left h
  have hnul : termByte = 0 := fbIsNullByte_eq_zero termByte (bool_and_right h)
  have hterm := fbVerifyRange_sound bufLen (strOff + 4 + strLen) 1 (bool_and_right h3)
  exact ⟨hterm.2, hnul⟩

/-- Characterization of `fbFlexByteWidthValid`: power-of-two width `≤ 8` is strictly in `{1,2,4,8}`. -/
theorem fbFlexByteWidthValid_sound (bw : Nat) (h : fbFlexByteWidthValid bw = true) :
    bw = 1 ∨ bw = 2 ∨ bw = 4 ∨ bw = 8 := by
  unfold fbFlexByteWidthValid at h
  have hpow := isPow2Nat_sound bw (bool_and_left h)
  have hle : bw ≤ 8 := of_decide_eq_true (bool_and_right h)
  rcases hpow.2 with ⟨k, hk⟩
  rw [hk] at hle
  cases k with
  | zero => exact Or.inl hk
  | succ k1 =>
    cases k1 with
    | zero => exact Or.inr (Or.inl hk)
    | succ k2 =>
      cases k2 with
      | zero => exact Or.inr (Or.inr (Or.inl hk))
      | succ k3 =>
        cases k3 with
        | zero => exact Or.inr (Or.inr (Or.inr hk))
        | succ k4 =>
          have h16 : 16 ≤ 2 ^ (k4 + 4) := by
            have hge : 4 ≤ k4 + 4 := Nat.le_add_left 4 k4
            exact Nat.pow_le_pow_right (by decide : 0 < 2) hge
          have hbad : 16 ≤ 8 := Nat.le_trans h16 hle
          exact False.elim (Nat.not_le.mpr (by decide : 8 < 16) hbad)

/-- `FB06` (`H6`, `PR #6977`/`5a0c3366`/`d8b7041d`/`f8148b8d`): Universal soundness of
    `fbVerifyFlexClean` against Tier-1 `FlexVerifierSpec`. -/
theorem fbVerifyFlexClean_sound : FlexVerifierSpec fbVerifyFlexClean := by
  intro bufLen bw fbtType refOff relOff depth numVecs trackerExisting packedType h
  unfold fbVerifyFlexClean at h
  have h10 := bool_and_left h
  have hreuseB := bool_and_right h
  have h9 := bool_and_left h10
  have hvecs : numVecs ≤ bufLen := of_decide_eq_true (bool_and_right h10)
  have h8 := bool_and_left h9
  have hdepth : depth ≤ FB_FLEX_MAX_DEPTH := of_decide_eq_true (bool_and_right h9)
  have h7 := bool_and_left h8
  have halign : (refOff - relOff) % bw = 0 := of_decide_eq_true (bool_and_right h8)
  have h6 := bool_and_left h7
  have hrelRef : relOff ≤ refOff := of_decide_eq_true (bool_and_right h7)
  have h5 := bool_and_left h6
  have hrelBuf : relOff ≤ bufLen := of_decide_eq_true (bool_and_right h6)
  have h4 := bool_and_left h5
  have htype : fbtType < FB_FLEX_MAX_TYPE := of_decide_eq_true (bool_and_right h5)
  have h3 := bool_and_left h4
  have hrefIn : refOff + bw ≤ bufLen := of_decide_eq_true (bool_and_right h4)
  have h2 := bool_and_left h3
  have hbwRoom : bw + 2 ≤ bufLen := of_decide_eq_true (bool_and_right h3)
  have hmin : 3 ≤ bufLen := of_decide_eq_true (bool_and_left h2)
  have hbw := fbFlexByteWidthValid_sound bw (bool_and_right h2)
  have hreuse : trackerExisting = 0 ∨ trackerExisting = packedType := by
    cases bool_or_cases hreuseB with
    | inl h0 => exact Or.inl (of_decide_eq_true h0)
    | inr hp => exact Or.inr (of_decide_eq_true hp)
  exact ⟨hmin, hbw, hbwRoom, hrefIn, htype, hrelRef, hrelBuf, halign, hdepth, hvecs, hreuse⟩

/-- `M2` soundness: `fbFlexStringTermClean` satisfies Tier-1 `FlexStringTermSpec`. -/
theorem fbFlexStringTermClean_sound : FlexStringTermSpec fbFlexStringTermClean := by
  intro bufLen strOff strLen h
  unfold fbFlexStringTermClean at h
  exact fbVerifyRange_sound bufLen strOff (strLen + 1) (bool_and_right h)

end FlatBuffersCodeCert.Proofs.StringFlexVerifier
