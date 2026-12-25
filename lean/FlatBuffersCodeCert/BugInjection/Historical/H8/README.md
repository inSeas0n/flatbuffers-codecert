# BugInjection Slot `H8` (FB-PR-7883-8591)

- **Anchor:** e5fc3b16 / PR #7883 / PR #8591
- **Target Headers:** `include/flatbuffers/vector_downward.h`, `include/flatbuffers/flatbuffer_builder.h`
- **Reverse Patch:** `patches/H8.diff` (SHA-256 `a4dbb6e7bf07e64478fdf0a6488e3eb17c299cfc6c09eff46513d2c0314cc55c`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H8.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H8_BUILDER_SCRATCH_COLLISION`

Revert scratch-aware unused_buffer_size() in vector_downward.h and single-Finish assert in flatbuffer_builder.h.
