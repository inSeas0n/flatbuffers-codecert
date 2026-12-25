# BugInjection Slot `H2` (CVE-2026-116734-CLASS)

- **Anchor:** PR #7304 / PR #7438 / CVE-2026-116734 class
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/H2.diff` (SHA-256 `ada72f29c91f2c5a2ef4f993e6e1941544328a4444af3e01f6e781fac15d0394`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H2.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H2_UOFFSET_WRAPAROUND`

Revert non-negative soffset_t cast guard and introduce 32-bit uoffset_t wrap-around in VerifyOffset (include/flatbuffers/verifier.h). Note: on x86_64 LP64 hosts, `patches/H2.diff` narrows `start + o` via `static_cast<OffsetT>(start + o)` to reproduce the historical 32-bit/ILP32 wrap-around class.
