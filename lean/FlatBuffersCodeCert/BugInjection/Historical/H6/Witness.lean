namespace FlatBuffersCodeCert.BugInjection.Historical.H6

/-- `W6` (`PR #6977`/`5a0c3366`/`d8b7041d`/`f8148b8d`):
    Clause 1 (recursion): `depth = 65 > 64`.
    Clause 2 (`reuse_tracker_` type confusion): `trackerExisting = 100` (`FBT_BLOB`) vs `packedType = 38` (`FBT_MAP`). -/
def h6BufLen : Nat := 32
def h6Bw : Nat := 4
def h6Type : Nat := 9
def h6RefOff : Nat := 24
def h6RelOff : Nat := 12
def h6Depth : Nat := 65
def h6NumVecs : Nat := 10
def h6TrackerExisting : Nat := 100
def h6PackedType : Nat := 38

end FlatBuffersCodeCert.BugInjection.Historical.H6
