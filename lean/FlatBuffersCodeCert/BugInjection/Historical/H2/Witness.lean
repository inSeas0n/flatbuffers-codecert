import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.BugInjection.Historical.H2

/-- `W2` (`PR #7304` / `CVE-2026-116734` class): `bufLen = 64`, `start = 16`,
    `uoff = 0xFFFFFFF0 = 4294967280` (`start + uoff = 2^32`, wraps to `0 < 64` in 32-bit). -/
def h2BufLen : Nat := 64
def h2Tableo : Nat := 8
def h2Soff : Int := 8
def h2Start : Nat := 16
def h2Uoff : Nat := 4294967280

end FlatBuffersCodeCert.BugInjection.Historical.H2
