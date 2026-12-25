import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.Spec.ComplexityVectorBounds

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- Default `VerifierTemplate::Options::max_depth` (`verifier.h:31`). -/
def FB_DEFAULT_MAX_DEPTH : Nat := 64

/-- Default `VerifierTemplate::Options::max_tables` (`verifier.h:33`). -/
def FB_DEFAULT_MAX_TABLES : Nat := 1000000

/-- Operational state of `VerifierTemplate` complexity counters (`verifier.h:286-298`). -/
structure ComplexityState where
  depth : Nat
  numTables : Nat
  maxDepth : Nat
  maxTables : Nat
deriving DecidableEq, Repr

/-- Symmetric violation observer shared identically by clean and reverted transition systems:
    latches `true` whenever `depth > maxDepth` or `numTables > maxTables`. -/
def fbComplexityViol (s : ComplexityState) : Bool :=
  decide (s.maxDepth < s.depth) || decide (s.maxTables < s.numTables)

/-- Initial complexity state (`depth = 0`, `numTables = 0`, configured limits). -/
def fbComplexityInit (maxD maxT : Nat) (s : ComplexityState) : Prop :=
  s.depth = 0 ∧ s.numTables = 0 ∧ s.maxDepth = maxD ∧ s.maxTables = maxT

/-- Clean operational `VerifyComplexity()` / `EndTable()` single-step relation (`verifier.h:286-298`):
    - Enter table: requires `depth + 1 ≤ maxDepth ∧ numTables + 1 ≤ maxTables`
    - Exit table (`EndTable`): decrements `depth` when `0 < depth`, leaving `numTables` unchanged. -/
inductive fbComplexityStepClean : ComplexityState → ComplexityState → Prop where
  | enterTable (s : ComplexityState)
      (hd : s.depth + 1 ≤ s.maxDepth)
      (ht : s.numTables + 1 ≤ s.maxTables) :
      fbComplexityStepClean s { s with depth := s.depth + 1, numTables := s.numTables + 1 }
  | endTable (s : ComplexityState) (hpos : 0 < s.depth) :
      fbComplexityStepClean s { s with depth := s.depth - 1 }

/-- Reverted `H3` operational step: drops `numTables + 1 ≤ maxTables` guard in `VerifyComplexity()`,
    permitting unbounded DAG table visits while `depth ≤ maxDepth`. -/
inductive fbComplexityStepReverted : ComplexityState → ComplexityState → Prop where
  | enterTable (s : ComplexityState)
      (hd : s.depth + 1 ≤ s.maxDepth) :
      fbComplexityStepReverted s { s with depth := s.depth + 1, numTables := s.numTables + 1 }
  | endTable (s : ComplexityState) (hpos : 0 < s.depth) :
      fbComplexityStepReverted s { s with depth := s.depth - 1 }

/-- Clean `ConstellationCore.BugCert.obsSys` for `FB03` (`H3`). -/
def fbComplexitySysClean (maxD maxT : Nat) : TransSys (ObsState ComplexityState) :=
  obsSys (fbComplexityInit maxD maxT) fbComplexityStepClean fbComplexityViol

/-- Reverted `ConstellationCore.BugCert.obsSys` for `H3` (identical observer `fbComplexityViol`). -/
def fbComplexitySysReverted (maxD maxT : Nat) : TransSys (ObsState ComplexityState) :=
  obsSys (fbComplexityInit maxD maxT) fbComplexityStepReverted fbComplexityViol

/-- Executable single-step admission check mirroring `VerifyComplexity()` for golden parity. -/
def fbCheckComplexityClean (depth numTables maxDepth maxTables : Nat) : Bool :=
  decide (depth + 1 ≤ maxDepth) && decide (numTables + 1 ≤ maxTables)

/-- Reverted executable admission check omitting `numTables + 1 ≤ maxTables`. -/
def fbCheckComplexityReverted (depth _numTables maxDepth _maxTables : Nat) : Bool :=
  decide (depth + 1 ≤ maxDepth)

/-- Clean `FB04` (`H4`, `PR #7304`/`#7490`/`#9081` class) model of
    `VerifierTemplate::VerifyVectorOrString<uoffset_t>` (`verifier.h:146-162`).
    Pairs `MemLayout.mulFitsBound` with the strict division pre-guard `vecLen < maxSize / elemSize`. -/
def fbVerifyVectorClean (bufLen maxSize vecOff vecLen elemSize : Nat) : Bool :=
  decide (0 < elemSize) &&
  fbVerifyAlign vecOff 4 &&
  fbVerifyRange bufLen vecOff 4 &&
  decide (vecLen < maxSize / elemSize) &&
  mulFitsBound vecLen elemSize maxSize &&
  fbVerifyRange bufLen vecOff (4 + vecLen * elemSize)

/-- Reverted `H4` model: drops `vecLen < maxSize / elemSize` and wraps `4 + vecLen * elemSize`
    modulo `2^32` before checking `Verify(vecOff, wrappedByteSize)`. -/
def fbVerifyVectorReverted (bufLen _maxSize vecOff vecLen elemSize : Nat) : Bool :=
  decide (0 < elemSize) &&
  fbVerifyAlign vecOff 4 &&
  fbVerifyRange bufLen vecOff 4 &&
  fbVerifyRange bufLen vecOff ((4 + vecLen * elemSize) % FB_POW32)

end FlatBuffersCodeCert.Spec.ComplexityVectorBounds
