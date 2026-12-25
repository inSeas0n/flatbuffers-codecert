# BugInjection Slot `H3` (FB-COMPLEXITY-DAG-DOS)

- **Anchor:** VerifierTemplate::VerifyComplexity max_tables ceiling
- **Target Headers:** `include/flatbuffers/verifier.h`
- **Reverse Patch:** `patches/H3.diff` (SHA-256 `8ab84a757cd9600e454c5c1a8665fa0e4f4f065f38b509ac305e653d0958912c`)
- **Lean Disproof:** `FlatBuffersCodeCert.BugInjection.Historical.H3.buggy_not_safe` (`0 sorry`, `ConstellationCore.BugCert`)
- **Live C++17 Witness Token:** `WITNESS_H3_DAG_MAX_TABLES_BYPASS`

Revert monotonic num_tables_ <= opts_.max_tables ceiling in VerifyComplexity (include/flatbuffers/verifier.h).
