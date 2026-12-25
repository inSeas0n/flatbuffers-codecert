import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds

namespace FlatBuffersCodeCert.BugInjection.Historical.H3

open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- `W3` (DAG bomb): `maxDepth = 64`, `maxTables = 2`, 3 enter+exit cycles reach `numTables = 3 > 2`
    while `depth` never exceeds `1`. -/
def h3MaxDepth : Nat := 64
def h3MaxTables : Nat := 2

def h3St0 : ObsState ComplexityState :=
  { core := { depth := 0, numTables := 0, maxDepth := 64, maxTables := 2 }, violated := false }

def h3St1 : ObsState ComplexityState :=
  { core := { depth := 1, numTables := 1, maxDepth := 64, maxTables := 2 }, violated := false }

def h3St2 : ObsState ComplexityState :=
  { core := { depth := 0, numTables := 1, maxDepth := 64, maxTables := 2 }, violated := false }

def h3St3 : ObsState ComplexityState :=
  { core := { depth := 1, numTables := 2, maxDepth := 64, maxTables := 2 }, violated := false }

def h3St4 : ObsState ComplexityState :=
  { core := { depth := 0, numTables := 2, maxDepth := 64, maxTables := 2 }, violated := false }

def h3St5 : ObsState ComplexityState :=
  { core := { depth := 1, numTables := 3, maxDepth := 64, maxTables := 2 }, violated := true }

end FlatBuffersCodeCert.BugInjection.Historical.H3
