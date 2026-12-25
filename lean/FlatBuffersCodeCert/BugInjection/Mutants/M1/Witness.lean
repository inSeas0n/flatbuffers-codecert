namespace FlatBuffersCodeCert.BugInjection.Mutants.M1

/-- `WM1` (Mutant M1): odd `vtableo = 9` inside `bufLen = 32` with even `vsize = 4`
    (`9 + 4 = 13 ≤ 32`), bypassing 2-byte vtable alignment when `Verify<voffset_t>(vtableo)`
    is weakened to `Verify(vtableo, sizeof(voffset_t))`. -/
def m1BufLen : Nat := 32
def m1Vtableo : Nat := 9
def m1Vsize : Nat := 4

end FlatBuffersCodeCert.BugInjection.Mutants.M1
