# BugInjection Slot `H6` (FB-PR-6977-FLEX)

- **Anchor:** PR #6977 / 5a0c3366 / d8b7041d / f8148b8d
- **Target Headers:** `include/flatbuffers/flexbuffers.h`
- **Reverse Patch:** `patches/H6.diff` (SHA-256 `cf0bf91b625ac3ab0c095ab95fe43842002458d22568b81aa732e9c89df83ed1`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H6.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H6_FLEXBUFFERS_REUSE_DEPTH_BYPASS`

Revert FLEX_CHECK_VERIFIED conflicting-type check and VerifyVector max_depth_ ceiling in include/flatbuffers/flexbuffers.h.
