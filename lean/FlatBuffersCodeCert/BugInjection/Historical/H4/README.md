# BugInjection Slot `H4` (FB-PR-7304-7490)

- **Anchor:** PR #7304 / PR #7490 / PR #9081 class
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/H4.diff` (SHA-256 `dcdc5b95ec642298ec7284e4199897f817d74eeb3afca2d79b283267a9527a49`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H4.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H4_VECTOR_MUL_OVERFLOW`

Revert size < opts_.max_size / elem_size division guard and narrow byte_size to 32-bit LenT in VerifyVectorOrString (include/flatbuffers/verifier.h). Note: on x86_64 LP64 hosts, `patches/H4.diff` narrows `byte_size` via `static_cast<LenT>(...)` to reproduce the historical 32-bit/ILP32 multiplication wrap-around class.
