# BugInjection Slot `H1` (FB-PR-7018-7438)

- **Anchor:** PR #7018 / PR #7438 / Issue #8957
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/H1.diff` (SHA-256 `ce854ba360ad1a0eddff43b92f8d83ea51009bd2c65385b99c5fb872fb5ffec3`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H1.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H1_VTABLE_OOB_SIZE`

Revert Verify(vtableo, vsize) full vtable bounds check in VerifyTableStart (include/flatbuffers/verifier.h).
