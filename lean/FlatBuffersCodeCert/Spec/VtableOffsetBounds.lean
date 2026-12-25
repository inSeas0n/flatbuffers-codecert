import Vendor.ConstellationCoreSingle

namespace FlatBuffersCodeCert.Spec.VtableOffsetBounds

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout

/-- Maximum 32-bit FlatBuffers buffer length (`FLATBUFFERS_MAX_BUFFER_SIZE = INT32_MAX`). -/
def FB_MAX_BUFFER_SIZE : Nat := 2147483647

/-- `2^31`: upper bound for non-negative signed 32-bit `soffset_t`. -/
def FB_POW31 : Nat := 2147483648

/-- `2^32`: 32-bit unsigned offset modulus. -/
def FB_POW32 : Nat := 4294967296

/-- Exact `VerifierTemplate::Verify(elem, elem_len)` (`verifier.h:78-85`):
    `elem_len < bufLen && elem + elem_len <= bufLen` (via `ByteSec.sliceInBounds`). -/
def fbVerifyRange (bufLen elem elemLen : Nat) : Bool :=
  decide (elemLen < bufLen) && sliceInBounds elem elemLen bufLen

/-- Exact `VerifierTemplate::VerifyAlignment(elem, align)` with `check_alignment = true`. -/
def fbVerifyAlign (elem align : Nat) : Bool :=
  isPow2Nat align && decide (elem % align = 0)

/-- Clean `FB01` (`H1`) model of `VerifyTableStart` vtable header, alignment, even-size,
    and full-vtable containment (`verifier.h:184-200`). -/
def fbVerifyVtableClean (bufLen vtableo vsize : Nat) : Bool :=
  fbVerifyAlign vtableo 2 &&
  fbVerifyRange bufLen vtableo 2 &&
  decide (vsize % 2 = 0) &&
  fbVerifyRange bufLen vtableo vsize

/-- Reverted `H1` (`PR #7018`/`#7438`) model: checks 2-byte vtable header and even `vsize`,
    but omits full `Verify(vtableo, vsize)` containment. -/
def fbVerifyVtableReverted (bufLen vtableo vsize : Nat) : Bool :=
  fbVerifyAlign vtableo 2 &&
  fbVerifyRange bufLen vtableo 2 &&
  decide (vsize % 2 = 0)

/-- Clean `M1` model: checks vtable alignment + 2-byte header + full vtable range. -/
def fbVerifyVtableAlignClean (bufLen vtableo vsize : Nat) : Bool :=
  fbVerifyVtableClean bufLen vtableo vsize

/-- Mutant `M1` model: drops `VerifyAlignment(vtableo, 2)` in `VerifyTableStart` while
    retaining `Verify(vtableo, 2)` and `Verify(vtableo, vsize)`. -/
def fbVerifyVtableAlignMutant (bufLen vtableo vsize : Nat) : Bool :=
  fbVerifyRange bufLen vtableo 2 &&
  decide (vsize % 2 = 0) &&
  fbVerifyRange bufLen vtableo vsize

/-- Structural non-negative check on `Int` (avoids `Classical.choice` decidable `Int` order). -/
def fbIntNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Exact `FB02` (`H2`) model of LP64 `VerifyTableStart` signed `soffset_t` delta +
    `VerifyOffset<uoffset_t, soffset_t>` (`verifier.h:190-191, 264-277`). -/
def fbVerifyOffsetsClean (bufLen tableo : Nat) (soff : Int) (start uoff : Nat) : Bool :=
  let delta : Int := Int.ofNat tableo - soff
  fbIntNonneg delta &&
  fbVerifyRange bufLen delta.toNat 2 &&
  decide (0 < uoff) &&
  decide (uoff < FB_POW31) &&
  fbVerifyRange bufLen (start + uoff) 1

/-- Reverted `H2` (`PR #7304` / `CVE-2026-116734` class) model: omits `static_cast<soffset_t>(o) >= 0`
    and checks the 32-bit wrapped target `(start + uoff) % 2^32` against `bufLen`. -/
def fbVerifyOffsetsReverted (bufLen tableo : Nat) (soff : Int) (start uoff : Nat) : Bool :=
  let delta : Int := Int.ofNat tableo - soff
  fbIntNonneg delta &&
  fbVerifyRange bufLen delta.toNat 2 &&
  decide (0 < uoff) &&
  fbVerifyRange bufLen ((start + uoff) % FB_POW32) 1

/-- Helper check combining `mmapSubrangeSafe` for aligned table-field subwindow reads. -/
def fbTableVtableSubwindowOk (vtableo field bufLen : Nat) : Bool :=
  mmapSubrangeSafe vtableo field 2 bufLen 2

end FlatBuffersCodeCert.Spec.VtableOffsetBounds
