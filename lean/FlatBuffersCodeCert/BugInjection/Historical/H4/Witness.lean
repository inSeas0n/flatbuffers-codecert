import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.BugInjection.Historical.H4

open FlatBuffersCodeCert.Spec.VtableOffsetBounds

/-- `W4` (`PR #7304`/`#7490`/`#9081` class): `bufLen = 64`, `vecOff = 8`, `vecLen = 536870913` (`0x20000001`),
    `elemSize = 8` -> exact `4 + 536870913 * 8 = 4294967308`, wraps mod `2^32` to `12` (`8 + 12 = 20 ≤ 64`). -/
def h4BufLen : Nat := 64
def h4MaxSize : Nat := FB_MAX_BUFFER_SIZE
def h4VecOff : Nat := 8
def h4VecLen : Nat := 536870913
def h4ElemSize : Nat := 8

end FlatBuffersCodeCert.BugInjection.Historical.H4
