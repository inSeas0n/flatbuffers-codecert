namespace FlatBuffersCodeCert.BugInjection.Historical.H5

/-- `W5` (`PR #9072` / `#7438`):
    Clause 1 (`VerifyString`): `bufLen = 32`, `strOff = 12`, `strLen = 16`, `end = 32` (at EOF), `termByte = 0x41`.
    Clause 2 (`flexbuffers::VerifyKey`): `[0x41, 0x42, 0x43]` contains zero `0x00` terminator. -/
def h5BufLen : Nat := 32
def h5StrOff : Nat := 12
def h5StrLen : Nat := 16
def h5TermByte : Nat := 65
def h5KeyBytes : List Nat := [65, 66, 67]

end FlatBuffersCodeCert.BugInjection.Historical.H5
