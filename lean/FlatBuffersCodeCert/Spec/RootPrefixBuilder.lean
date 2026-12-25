import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.Spec.RootPrefixBuilder

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- `FLATBUFFERS_MIN_BUFFER_SIZE = 4 + 4 + 2 + 2 = 12` (`base.h:349`). -/
def FB_MIN_BUFFER_SIZE : Nat := 12

/-- Clean `FB07` (`H7`, `PR #7440`/`#7957`/`#9196` class) model of
    `VerifyBufferFromStart` and `VerifySizePrefixedBuffer` (`verifier.h:202-262`).
    Avoids `ite` via explicit `Bool` match on `sizePrefixed`. -/
def fbVerifyRootClean
    (bufLen : Nat) (sizePrefixed : Bool) (prefixVal : Nat)
    (hasIdent : Bool) (rootOff : Nat) : Bool :=
  match sizePrefixed with
  | false =>
    decide (FB_MIN_BUFFER_SIZE ≤ bufLen) &&
    (match hasIdent with | false => true | true => decide (8 ≤ bufLen)) &&
    fbVerifyRange bufLen 0 4 &&
    decide (0 < rootOff) &&
    decide (rootOff < FB_POW31) &&
    fbVerifyRange bufLen rootOff 1
  | true =>
    decide (FB_MIN_BUFFER_SIZE ≤ bufLen) &&
    fbVerifyRange bufLen 0 4 &&
    decide (prefixVal + 4 ≤ bufLen) &&
    (match hasIdent with | false => true | true => decide (12 ≤ bufLen)) &&
    fbVerifyRange bufLen 4 4 &&
    decide (0 < rootOff) &&
    decide (rootOff < FB_POW31) &&
    fbVerifyRange bufLen (4 + rootOff) 1

/-- Reverted `H7` model: omits `FLATBUFFERS_MIN_BUFFER_SIZE (12)` and `prefixVal + 4 ≤ bufLen`
    bounds in `VerifySizePrefixedBuffer` / `VerifyBufferFromStart`. -/
def fbVerifyRootReverted
    (bufLen : Nat) (sizePrefixed : Bool) (_prefixVal : Nat)
    (hasIdent : Bool) (rootOff : Nat) : Bool :=
  match sizePrefixed with
  | false =>
    (match hasIdent with | false => true | true => decide (8 ≤ bufLen)) &&
    fbVerifyRange bufLen 0 4 &&
    decide (0 < rootOff) &&
    decide (rootOff < FB_POW31) &&
    fbVerifyRange bufLen rootOff 1
  | true =>
    fbVerifyRange bufLen 0 4 &&
    (match hasIdent with | false => true | true => decide (12 ≤ bufLen)) &&
    fbVerifyRange bufLen 4 4 &&
    decide (0 < rootOff) &&
    decide (rootOff < FB_POW31) &&
    fbVerifyRange bufLen (4 + rootOff) 1

/-- Growth step of `vector_downward::reallocate` (`vector_downward.h:282-284`):
    `max(reqLen, oldRes > 0 ? oldRes / 2 : initSize)`. -/
def fbBuilderGrowth (oldRes reqLen initSize : Nat) : Nat :=
  let base := match oldRes with | 0 => initSize | _ + 1 => oldRes / 2
  match decide (base ≤ reqLen) with
  | true => reqLen
  | false => base

/-- Clean `FB08` (`H8`) `vector_downward::ensure_space` + `reallocate` + `PreAlign`
    (`vector_downward.h:144-176, 278-293`, `flatbuffer_builder.h:529-534`).
    Returns `(newReserved, newSize, pad)` using `ConstellationCore.MemLayout.alignPad`. -/
def fbBuilderAllocClean
    (oldRes oldSize oldScratch reqLen minAlign initSize align : Nat) : Nat × Nat × Nat :=
  let unused := oldRes - (oldSize + oldScratch)
  let growth := fbBuilderGrowth oldRes reqLen initSize
  let newRes :=
    match decide (unused < reqLen) with
    | true => alignPad (oldRes + growth) minAlign
    | false => oldRes
  let newSize := oldSize + reqLen
  let pad := alignPad newSize align - newSize
  (newRes, newSize, pad)

/-- Reverted `H8` (`vector_downward.h:174-176`) model: computes `unused := oldRes - oldSize`,
    ignoring `oldScratch` and allowing downward data to collide with the upward scratchpad. -/
def fbBuilderAllocReverted
    (oldRes oldSize _oldScratch reqLen minAlign initSize align : Nat) : Nat × Nat × Nat :=
  let unused := oldRes - oldSize
  let growth := fbBuilderGrowth oldRes reqLen initSize
  let newRes :=
    match decide (unused < reqLen) with
    | true => alignPad (oldRes + growth) minAlign
    | false => oldRes
  let newSize := oldSize + reqLen
  let pad := alignPad newSize align - newSize
  (newRes, newSize, pad)

/-- Operational `FlatBufferBuilder` single-`Finish` lifecycle state (`flatbuffer_builder.h:1293-1318`). -/
structure BuilderFinishState where
  finished : Bool
  finishCount : Nat
deriving DecidableEq, Repr

/-- Symmetric violation observer: latches `true` iff `Finish()` executed more than once. -/
def fbBuilderFinishViol (s : BuilderFinishState) : Bool :=
  decide (1 < s.finishCount)

/-- Initial builder state (`finished = false`, `finishCount = 0`). -/
def fbBuilderFinishInit (s : BuilderFinishState) : Prop :=
  s.finished = false ∧ s.finishCount = 0

/-- Clean `Finish()` / `Clear()` transition relation: `Finish()` requires `finished = false`;
    `Clear()` resets `finished = false` and `finishCount = 0`. -/
inductive fbBuilderFinishStepClean : BuilderFinishState → BuilderFinishState → Prop where
  | finishOnce (s : BuilderFinishState) (hnot : s.finished = false) (hzero : s.finishCount = 0) :
      fbBuilderFinishStepClean s { finished := true, finishCount := 1 }
  | clear (s : BuilderFinishState) :
      fbBuilderFinishStepClean s { finished := false, finishCount := 0 }

/-- Reverted `H8` Clause 2 relation: omits `FLATBUFFERS_ASSERT(!finished)` allowing double `Finish()`. -/
inductive fbBuilderFinishStepReverted : BuilderFinishState → BuilderFinishState → Prop where
  | finishAny (s : BuilderFinishState) :
      fbBuilderFinishStepReverted s { finished := true, finishCount := s.finishCount + 1 }
  | clear (s : BuilderFinishState) :
      fbBuilderFinishStepReverted s { finished := false, finishCount := 0 }

/-- Clean `ConstellationCore.BugCert.obsSys` for `FlatBufferBuilder` single-Finish (`FB08`). -/
def fbBuilderFinishSysClean : TransSys (ObsState BuilderFinishState) :=
  obsSys fbBuilderFinishInit fbBuilderFinishStepClean fbBuilderFinishViol

/-- Reverted `ConstellationCore.BugCert.obsSys` for double-Finish (`H8`). -/
def fbBuilderFinishSysReverted : TransSys (ObsState BuilderFinishState) :=
  obsSys fbBuilderFinishInit fbBuilderFinishStepReverted fbBuilderFinishViol

/-- Executable check for golden parity: `vector_downward` headroom, `max_size_` ceiling
    (`vector_downward.h:144-152`), `PreAlign`, and single-Finish (`flatbuffer_builder.h:1293-1318`).
    Kept strictly disjoint from `VerifyAlignmentRequirements` (Holdout Seed S4). -/
def fbCheckBuilderClean
    (oldRes oldSize oldScratch reqLen minAlign initSize align maxBufSize : Nat)
    (wasFinished : Bool) : Bool :=
  let r := fbBuilderAllocClean oldRes oldSize oldScratch reqLen minAlign initSize align
  decide (oldSize + oldScratch ≤ oldRes) &&
  decide (oldSize < maxBufSize) &&
  decide (0 < minAlign) &&
  decide (0 < initSize) &&
  decide (0 < align) &&
  decide (0 < reqLen) &&
  decide (oldRes ≤ r.1) &&
  decide (r.2.1 + oldScratch ≤ r.1) &&
  decide ((r.2.1 + r.2.2) % align = 0) &&
  (match wasFinished with | false => true | true => false)

end FlatBuffersCodeCert.Spec.RootPrefixBuilder
