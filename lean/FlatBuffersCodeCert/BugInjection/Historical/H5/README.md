# BugInjection Slot `H5` (FB-PR-9072-7438)

- **Anchor:** PR #9072 (a6979fe14a) / PR #7438
- **Target Headers:** `include/flatbuffers/verifier.h`, `include/flatbuffers/flexbuffers.h`
- **Reverse Patch:** `patches/H5.diff` (SHA-256 `612509345649a9a372207e424b6881a8829dcaaff2d5a6e5b1c2d399bc03a651`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H5.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H5_UNTERMINATED_STRING_OR_KEY`

Revert VerifyString NUL terminator check (verifier.h) and invert FlexBuffers VerifyKey EOF return (PR #9072, flexbuffers.h).
