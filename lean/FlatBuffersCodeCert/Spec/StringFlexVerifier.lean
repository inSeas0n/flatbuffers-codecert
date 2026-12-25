import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.Spec.StringFlexVerifier

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Maximum FlexBuffers type tag exclusive bound (`FBT_MAX_TYPE = 37`, `flexbuffers.h:86`). -/
def FB_FLEX_MAX_TYPE : Nat := 37

/-- Default FlexBuffers recursion depth cap (`max_depth = 64`, `flexbuffers.h:1852`). -/
def FB_FLEX_MAX_DEPTH : Nat := 64

/-- Clean `FB05` (`H5`) model of `VerifierTemplate::VerifyString` (`verifier.h:137-143`):
    checks header + payload range, terminator byte at `end = strOff + 4 + strLen`,
    and `buf_[end] == '\0'` via `ByteSec.isNullByte`. -/
def fbVerifyStringClean (bufLen strOff strLen termByte : Nat) : Bool :=
  fbVerifyAlign strOff 4 &&
  fbVerifyRange bufLen strOff (4 + strLen) &&
  fbVerifyRange bufLen (strOff + 4 + strLen) 1 &&
  isNullByte termByte

/-- Reverted `H5` Clause 1 model: omits `Verify(end, 1)` and `buf_[end] == '\0'`. -/
def fbVerifyStringReverted (bufLen strOff strLen _termByte : Nat) : Bool :=
  fbVerifyAlign strOff 4 &&
  fbVerifyRange bufLen strOff (4 + strLen)

/-- Clean `FB05` (`H5`, post-`PR #9072`, commit `a6979fe14a`) model of
    `flexbuffers::Verifier::VerifyKey` (`flexbuffers.h:1976-1981`):
    scans bytes left-to-right and returns `true` iff a `0x00` byte is found in bounds. -/
def fbVerifyKeyClean : List Nat → Bool
  | [] => false
  | b :: rest => if isNullByte b then true else fbVerifyKeyClean rest

/-- Reverted pre-`PR #9072` `VerifyKey` logic inversion: returns `true` even when no `0x00`
    terminator exists before reaching `buf_ + size_`. -/
def fbVerifyKeyReverted : List Nat → Bool
  | [] => true
  | b :: rest => if isNullByte b then true else fbVerifyKeyReverted rest

/-- Exact `flexbuffers::Verifier::VerifyByteWidth` (`flexbuffers.h:1897`):
    `width ∈ {1, 2, 4, 8}` (characterized via `MemLayout.isPow2Nat width && width ≤ 8`). -/
def fbFlexByteWidthValid (bw : Nat) : Bool :=
  isPow2Nat bw && decide (bw ≤ 8)

/-- Clean `FB06` (`H6`, `PR #6977`/`5a0c3366`/`d8b7041d`/`f8148b8d`) model of
    `flexbuffers::Verifier::{VerifyBuffer, VerifyRef, VerifyVector, FLEX_CHECK_VERIFIED}`
    (`flexbuffers.h:1897-2062`). Enforces `bw + 2 ≤ bufLen` (`end - buf_ >= byte_width`)
    and `refOff + bw ≤ bufLen` alongside width, type, offset, alignment, depth & reuse checks. -/
def fbVerifyFlexClean
    (bufLen bw fbtType refOff relOff depth numVecs trackerExisting packedType : Nat) : Bool :=
  decide (3 ≤ bufLen) &&
  fbFlexByteWidthValid bw &&
  decide (bw + 2 ≤ bufLen) &&
  decide (refOff + bw ≤ bufLen) &&
  decide (fbtType < FB_FLEX_MAX_TYPE) &&
  decide (relOff ≤ bufLen) &&
  decide (relOff ≤ refOff) &&
  decide ((refOff - relOff) % bw = 0) &&
  decide (depth ≤ FB_FLEX_MAX_DEPTH) &&
  decide (numVecs ≤ bufLen) &&
  (decide (trackerExisting = 0) || decide (trackerExisting = packedType))

/-- Reverted `H6` model: omits `depth ≤ 64` recursion ceiling and `reuse_tracker_`
    conflicting-type rejection (`existing == 0 || existing == packed_type`). -/
def fbVerifyFlexReverted
    (bufLen bw fbtType refOff relOff _depth numVecs _trackerExisting _packedType : Nat) : Bool :=
  decide (3 ≤ bufLen) &&
  fbFlexByteWidthValid bw &&
  decide (bw + 2 ≤ bufLen) &&
  decide (refOff + bw ≤ bufLen) &&
  decide (fbtType < FB_FLEX_MAX_TYPE) &&
  decide (relOff ≤ bufLen) &&
  decide (relOff ≤ refOff) &&
  decide ((refOff - relOff) % bw = 0) &&
  decide (numVecs ≤ bufLen)

/-- Clean `M2` model of `flexbuffers::Verifier::VerifyRef` (`FBT_STRING`) terminator check
    (`flexbuffers.h:1985-1988, 2030-2031`): requires `VerifyFrom(strOff, strLen)` AND
    `VerifyTerminator` (`VerifyFrom(strOff, strLen + 1)`). -/
def fbFlexStringTermClean (bufLen strOff strLen : Nat) : Bool :=
  fbVerifyRange bufLen strOff strLen &&
  fbVerifyRange bufLen strOff (strLen + 1)

/-- Mutant `M2` model: drops `VerifyTerminator` (`VerifyFrom(strOff, strLen + 1)`) for
    `FBT_STRING` in `flexbuffers::Verifier::VerifyRef`. -/
def fbFlexStringTermMutant (bufLen strOff strLen : Nat) : Bool :=
  fbVerifyRange bufLen strOff strLen

end FlatBuffersCodeCert.Spec.StringFlexVerifier
