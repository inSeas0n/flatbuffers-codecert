# BugInjection Slot `H7` (FB-PR-7440-7957)

- **Anchor:** PR #7440 / PR #7957 / PR #9196 class
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/H7.diff` (SHA-256 `be2d0ea3c79eab5c65609e3abc97c288ae9619bd10d17806766f87de158fdbbb`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H7.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H7_ROOT_MIN_SIZE_OR_PREFIX_BYPASS`

Revert FLATBUFFERS_MIN_BUFFER_SIZE and size-prefix bounds checks in VerifyBufferFromStart / VerifySizePrefixedBuffer (include/flatbuffers/verifier.h).
