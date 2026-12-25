import FlatBuffersCodeCert.Spec.VtableOffsetBounds

namespace FlatBuffersCodeCert.BugInjection.Historical.H1

/-- `W1` (`PR #7018`/`#7438`/`Issue #8957`): 16-byte buffer with `vtableo = 12`, `vsize = 20`
    (even, aligned, `vtableo + 2 = 14 ≤ 16`, but `vtableo + vsize = 32 > 16`). -/
def h1BufLen : Nat := 16
def h1Vtableo : Nat := 12
def h1Vsize : Nat := 20
def h1Field : Nat := 12

end FlatBuffersCodeCert.BugInjection.Historical.H1
