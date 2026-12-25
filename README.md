<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg" />
    <img alt="FlatBuffersCodeCert v1.0.0: Pure-Init Lean 4.37.0 and C++17 ASan+UBSan Verification Suite for google/flatbuffers v26.12.11" src="assets/hero-light.svg" width="900" />
  </picture>
</p>

# FlatBuffersCodeCert (`v1.0.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25642343.svg)](https://doi.org/10.5281/zenodo.25642343)

**Pure-`Init` Lean `4.37.0` & Live Header-Only C++17 ASan+UBSan Real-Code Formal Verification Suite for [`google/flatbuffers@v26.12.11`](https://github.com/google/flatbuffers/tree/v26.12.11)**

> **Attribution & Non-Affiliation:** Authored by **Jordan D. Endres** (Independent Researcher, Madison, WI; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com)) with AI assistance from Antigravity (`Gemini 4 Neon (XHigh)`). Independent personal research; not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or the FlatBuffers maintainers.

<!-- fleet:constellation:start -->
Part of the **@inSeas0n Formal Verification Constellation** — building on [`ConstellationCore v1.7.0`](https://doi.org/10.5281/zenodo.25640207) (Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872)) alongside [`LlamaCppCodeCert`](https://doi.org/10.5281/zenodo.25552920) and [`QuicheCodeCert`](https://doi.org/10.5281/zenodo.25638771).
<!-- fleet:constellation:end -->

---

## Verified Headline Metrics (`0 B` GPU)

| Dimension | Verified Result | Source Artifact |
| :--- | :--- | :--- |
| **Upstream Target (Read-Only Pin)** | `google/flatbuffers` tag `v26.12.11` (`2dd7856f43061de02fae4f41470149fe108dd1b8`, `Apache-2.0`, 31 LF-canonical SHA-256 files) | [`artifacts/upstream_pin.json`](artifacts/upstream_pin.json) |
| **Pure-`Init` Lean `4.37.0` Kernel** | **47** positive modules (46 owned + 1 vendored `ConstellationCoreSingle.lean` v1.7.0), **111/111** Lake jobs, **0** Mathlib, **0** `sorry`, **0** `native_decide` | [`lean/lakefile.toml`](lean/lakefile.toml) |
| **Audited Public Theorems** | **102** project-owned public theorems (**82** zero-axiom `[]`, **20** `[propext]`, **0** `Classical.choice`, **0** `Quot.sound`) + **344** vendored canon = **446** total | [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar Challenge & Comparator** | **25** headline `example`s + **44** `#guard_msgs` axiom pins (`28 []`, `16 [propext]`), `comparator.json` == `comparator/flatbuffers.json` | [`lean/Challenge.lean`](lean/Challenge.lean), [`comparator.json`](comparator.json) |
| **Live C++17 ASan+UBSan Parity** | **200/200** deterministic Lean-emitted vectors (**100** accept / **100** reject, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`, **0** `extern "C"`) | [`artifacts/parity_report.json`](artifacts/parity_report.json) |
| **`BugInjection/` & CVE-Reintro** | **10/10** machine-checked disproofs (`0 sorry`) & **10/10** isolated `TemporaryDirectory()` catches (`PASS_BUG_CAUGHT`, `live_repo_unchanged = true`) | [`artifacts/cve_reintro_report.json`](artifacts/cve_reintro_report.json) |
| **Negative Controls** | **8/8** lowercase `lean/neg/neg_01..08.lean` fail kernel checking (`rc = 1`) | [`lean/neg/`](lean/neg/) |
| **Anti-Goodhart Dual TCB** | **2.1470%** Tier-1 (`92 / 4,285` project-owned LOC, vendor excluded; **1.0120%** across `9,091` full-repo LOC; **0-LOC delta** vs `rc trust-audit boundary`, `boundary_loc = 0`) | [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Live Upstream Security Status** | `CLEAR_PUBLIC_PATCHED_UPSTREAM` (`0` unpatched defects, `auto_embargo_latched = false`, defensive-only) | [`artifacts/live_audit_report.json`](artifacts/live_audit_report.json) |

---

## Formalized Verifier, FlexBuffers & Builder Bug Classes (`H1`–`H8`, `M1`–`M2`)

| Case | Upstream Anchor | Target Header(s) (`include/flatbuffers/`) | Security Property | Canonical Witness Token |
| :---: | :--- | :--- | :--- | :--- |
| **H1** | `PR #7018`, `PR #7438`, `Issue #8957` | `verifier.h`, `table.h` | `VerifyTableStart` aligned/even vtable start & full `Verify(vtableo, vsize)` containment | `WITNESS_H1_VTABLE_OOB_SIZE` |
| **H2** | `PR #7304`, `PR #7438`, `CVE-2026-116734` class | `verifier.h`, `base.h` | LP64 signed `soffset_t` delta & non-zero non-negative `uoffset_t` anti-wraparound | `WITNESS_H2_UOFFSET_WRAPAROUND` |
| **H3** | `VerifierTemplate::Options` | `verifier.h` | Monotonic `num_tables_ <= max_tables` & balanced `depth_ <= max_depth` DAG/cycle ceilings | `WITNESS_H3_DAG_MAX_TABLES_BYPASS` |
| **H4** | `PR #7304`, `PR #7490`, `PR #9081` class | `verifier.h`, `vector.h` | Division pre-guard `size < opts_.max_size / elem_size` prevents 32-bit `len * elem_size` wrap | `WITNESS_H4_VECTOR_MUL_OVERFLOW` |
| **H5** | `PR #9072` (`a6979fe14a`), `PR #7438` | `verifier.h`, `flexbuffers.h` | `VerifyString` `Verify(end, 1) && buf_[end] == '\0'` & post-`#9072` `VerifyKey` NUL scan | `WITNESS_H5_UNTERMINATED_STRING_OR_KEY` |
| **H6** | `PR #6977`, `5a0c3366`, `d8b7041d`, `f8148b8d` | `flexbuffers.h` | FlexBuffers bit-width `{1,2,4,8}`, `type < 37`, offset/align, `depth <= 64`, `reuse_tracker_` | `WITNESS_H6_FLEXBUFFERS_REUSE_DEPTH_BYPASS` |
| **H7** | `PR #7440`, `PR #7957`, `PR #9196` class | `verifier.h`, `base.h` | `FLATBUFFERS_MIN_BUFFER_SIZE (12)`, size-prefix `prefix + 4 <= size_`, identifier & root bounds | `WITNESS_H7_ROOT_MIN_SIZE_OR_PREFIX_BYPASS` |
| **H8** | `e5fc3b16`, `PR #7883`, `PR #8591` | `vector_downward.h`, `flatbuffer_builder.h` | Scratch-aware `unused_buffer_size()`, monotonic `reserved_`, `PreAlign`, & single-`Finish()` | `WITNESS_H8_BUILDER_SCRATCH_COLLISION` |
| **M1** | `FLATBUFFERS-MUT-M1` (Structural Mutant) | `verifier.h` | 2-byte `vtableo` `VerifyAlignment` enforcement inside `VerifyTableStart` | `WITNESS_M1_VTABLE_ALIGN_BYPASS` |
| **M2** | `FLATBUFFERS-MUT-M2` (Structural Mutant) | `flexbuffers.h` | `VerifyTerminator` length+1 room check for `FBT_STRING` in `flexbuffers::Verifier::VerifyRef` | `WITNESS_M2_FLEX_STRING_TERMINATOR_BYPASS` |

---

## Reproducing All Verification Gates

Run from the repository root (`flatbuffers-codecert/`):

```bash
# 1. Pure-Init Lean 4.37.0 build, Challenge/VerifyAxioms, & 200-vector LF emission parity
(cd lean && lake build)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean)
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean)
(cd lean && ./.lake/build/bin/emit_golden_vectors --stdout | diff -u ../artifacts/golden_vectors.json -)

# 2. Shallow-clone pinned read-only upstream google/flatbuffers@v26.12.11
git clone --depth 1 --branch v26.12.11 https://github.com/google/flatbuffers.git third_party/flatbuffers

# 3. Run deterministic verifier, 10/10 isolated TempDir CVE-reintro, Dual-TCB, & pytest
python3 scripts/verify_all.py --strict
python3 scripts/run_cve_reintro.py --pretty
python3 scripts/trust_audit.py boundary --repo . --self-test --pretty
pytest tests/ -v
```

See [`docs/REPORT.md`](docs/REPORT.md) for the complete technical report, [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) for the Anti-Goodhart Dual-TCB and modeling boundary audit, and [`SECURITY.md`](SECURITY.md) for the defensive-only disclosure policy.

## Licensing

Code is licensed under **MIT** ([`LICENSE`](LICENSE)), data and verification receipts under **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)), and documentation under **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0)). Upstream `google/flatbuffers` (`third_party/flatbuffers/`, gitignored) is licensed **Apache-2.0**.
