# BugInjection Slot `M1` (FLATBUFFERS-MUT-M1)

- **Anchor:** Structural Mutant M1 (VerifyTableStart vtable alignment)
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/M1.diff` (SHA-256 `7ab0b017c498f3001c74960834839296bd0cb9f0076ad0ec1d6580bce42acb63`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Mutants.M1.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_M1_VTABLE_ALIGN_BYPASS`

Mutant M1: weaken Verify<voffset_t>(vtableo) to unaligned Verify(vtableo, sizeof(voffset_t)) in VerifyTableStart (include/flatbuffers/verifier.h).
