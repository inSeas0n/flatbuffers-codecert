# BugInjection Slot `M2` (FLATBUFFERS-MUT-M2)

- **Anchor:** Structural Mutant M2 (FlexBuffers FBT_STRING VerifyTerminator)
- **Target Headers:** `include/flatbuffers/flexbuffers.h`
- **Reverse Patch:** `patches/M2.diff` (SHA-256 `a558d216eb46fb7d5850596813d805f6d52b289f529914af5744f1dc0a053412`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Mutants.M2.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_M2_FLEX_STRING_TERMINATOR_BYPASS`

Mutant M2: omit VerifyTerminator(String(p, r.byte_width_)) for FBT_STRING in flexbuffers::Verifier::VerifyRef (include/flatbuffers/flexbuffers.h).
