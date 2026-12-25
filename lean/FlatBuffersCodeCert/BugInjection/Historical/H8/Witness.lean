import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.RootPrefixBuilder

namespace FlatBuffersCodeCert.BugInjection.Historical.H8

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- `W8` (`e5fc3b16`/`PR #7883`/`#8591`):
    Clause 1 (`vector_downward`): `oldRes = 64`, `oldSize = 40`, `oldScratch = 16`, `reqLen = 16`:
    reverted `unused = 64 - 40 = 24 >= 16` skips reallocate -> `newSize + oldScratch = 72 > 64`.
    Clause 2 (double-`Finish`): `finishCount = 2 > 1` latches `violated = true`. -/
def h8OldRes : Nat := 64
def h8OldSize : Nat := 40
def h8OldScratch : Nat := 16
def h8ReqLen : Nat := 16
def h8MinAlign : Nat := 8
def h8InitSize : Nat := 64
def h8Align : Nat := 8

def h8Fin0 : ObsState BuilderFinishState :=
  { core := { finished := false, finishCount := 0 }, violated := false }

def h8Fin1 : ObsState BuilderFinishState :=
  { core := { finished := true, finishCount := 1 }, violated := false }

def h8Fin2 : ObsState BuilderFinishState :=
  { core := { finished := true, finishCount := 2 }, violated := true }

end FlatBuffersCodeCert.BugInjection.Historical.H8
