namespace FlatBuffersCodeCert.BugInjection.Mutants.M2

/-- `WM2` (Mutant M2): `bufLen = 8`, `strOff = 1`, `strLen = 7` — passes `VerifyFrom(1, 7)`
    (`7 < 8 ∧ 1 + 7 ≤ 8`), fails `VerifyTerminator` (`VerifyFrom(1, 8)` requires `8 < 8`). -/
def m2BufLen : Nat := 8
def m2StrOff : Nat := 1
def m2StrLen : Nat := 7

end FlatBuffersCodeCert.BugInjection.Mutants.M2
