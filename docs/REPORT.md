# FlatBuffersCodeCert Technical Report (`v1.0.0`)

**Target:** [`google/flatbuffers`](https://github.com/google/flatbuffers) release tag `v26.12.11` (commit `2dd7856f43061de02fae4f41470149fe108dd1b8`, Apache-2.0)  
**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; ORCID `0009-0007-1081-324X`; `https://jordanendres.com`) with AI assistance from Antigravity (`Gemini 4 Neon (XHigh)`)  
**Non-Affiliation:** Independent personal research; not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or the FlatBuffers maintainers.

---

## 1. Executive Summary

`FlatBuffersCodeCert` is a Pure-`Init` Lean `4.37.0` formal verification and C++17 ASan+UBSan differential testing suite for the zero-copy binary verifier, FlexBuffers verifier, and `FlatBufferBuilder` runtime of `google/flatbuffers@v26.12.11`. All formal proofs compile with `0` Mathlib, `0` `sorry`, `0` `native_decide`, `0` `Classical.choice`, and `0` `Quot.sound` (axioms strictly `<= {propext}`), consuming verbatim vendored `ConstellationCore v1.7.0` across 7 core pillars (`MemLayout`, `ByteSec`, `BugCert`, `Protocol`, `WireJson`, `CertComb`, `PairwiseWitness` plus `CryptoPrim.POW32`; `37` canon references, `PIN_VERIFIED`, `0` duplicate candidates).

The repository proves **102** project-owned public theorems (**82** zero-axiom `[]`, **20** `[propext]`) alongside **344** vendored canon theorems (**446** public theorems total), pins **25** anonymous headline restatements and **44** `#guard_msgs` axiom checks in `lean/Challenge.lean`, refutes **8/8** lowercase negative controls (`lean/neg/neg_01..08.lean`), achieves **200/200** bit-exact parity (`100` accept / `100` reject, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`) against live header-only C++17 ASan+UBSan `google/flatbuffers@v26.12.11`, and catches **10/10** historical and mutant reversions (`H1–H8`, `M1–M2`) inside disposable `TemporaryDirectory()` executions (`live_repo_unchanged = true`). Anti-Goodhart Dual-TCB accounting places the Tier-1 specification at **2.1470%** (`92 / 4,285` project-owned LOC excluding `4,806` code LOC of vendored canon; `1.0120%` across `9,091` full-repo LOC; `0`-LOC delta vs `rc trust-audit boundary`).

---

## 2. Upstream Pin & Historical Verifier Grounding

Upstream `google/flatbuffers` is shallow-cloned read-only into gitignored `third_party/flatbuffers/` at tag `v26.12.11` (annotated tag `3e3c9f77c0faa1116c93b87c7083d68c014b0c8c`, commit `2dd7856f43061de02fae4f41470149fe108dd1b8`, Apache-2.0). All `30` headers in `include/flatbuffers/*.h` plus `LICENSE` (`31` files total) are LF-canonically SHA-256-locked in `artifacts/upstream_pin.json` and checked live by `scripts/audit_live_flatbuffers.py` and `tests/test_flatbuffers_codecert.py`.

Eight already-patched verifier, FlexBuffers, and builder bug classes (`H1`–`H8`) plus two structural mutants (`M1`–`M2`) are modeled and tested defensively (strictly excluding open upstream issues `#9074` and `#9193` from exploit payloads):

1. **H1 (`FB01`, `PR #7018`/`#7438`/`Issue #8957`):** `VerifierTemplate::VerifyTableStart` (`verifier.h:184-200`) enforces 2-byte `vtableo` alignment, even `vsize`, and full `Verify(vtableo, vsize)` containment so `Table::GetOptionalFieldOffset` never reads out of bounds.
2. **H2 (`FB02`, `PR #7304`/`#7438`/`CVE-2026-116734` class):** `VerifyTableStart` LP64 signed `soffset_t` delta (`verifier.h:190-191`) plus `VerifyOffset<uoffset_t, soffset_t>` (`verifier.h:264-277`) forbid underflow, zero self-loops, negative signed offsets, and 32-bit unsigned wrap-around.
3. **H3 (`FB03`, `VerifyComplexity` DAG/cycle DoS):** `VerifyComplexity` / `EndTable` (`verifier.h:286-298`) enforce balanced `depth_ <= max_depth` and strictly monotonic `num_tables_ <= max_tables` (never decremented by `EndTable`).
4. **H4 (`FB04`, `PR #7304`/`#7490`/`#9081` class):** `VerifyVectorOrString` (`verifier.h:146-162`) checks `size < opts_.max_size / elem_size` before computing `sizeof(LenT) + elem_size * size`, eliminating 32-bit multiplication wrap-around.
5. **H5 (`FB05`, `PR #9072` `a6979fe14a` / `PR #7438`):** `VerifyString` (`verifier.h:137-143`) requires `Verify(end, 1) && buf_[end] == '\0'`, and `flexbuffers::Verifier::VerifyKey` (`flexbuffers.h:1976-1981`) returns `true` strictly when a `0x00` byte lies in `[p, buf_ + size_)`.
6. **H6 (`FB06`, `PR #6977`/`5a0c3366`/`d8b7041d`/`f8148b8d`):** `flexbuffers::Verifier` (`flexbuffers.h:1897-2062`) enforces `size_ >= 3`, byte width in `{1, 2, 4, 8}`, `bw + 2 <= size_`, `refOff + bw <= size_`, `0 <= type < FBT_MAX_TYPE (37)`, non-underflowing aligned indirect offsets, `depth_ <= 64`, `num_vectors_ <= size_`, and conflicting-type rejection in `reuse_tracker_`.
7. **H7 (`FB07`, `PR #7440`/`#7957`/`#9196` class):** `VerifyBufferFromStart` and `VerifySizePrefixedBuffer` (`verifier.h:202-262`) enforce `size_ >= FLATBUFFERS_MIN_BUFFER_SIZE (12)`, `ReadScalar<SizeT>(buf_) + sizeof(SizeT) <= size_`, file identifier bounds, and non-zero non-negative root offsets.
8. **H8 (`FB08`, `e5fc3b16`/`PR #7883`/`#8591`):** `vector_downward::unused_buffer_size` (`vector_downward.h:174-176`) accounts for `scratch_` so downward data and upward scratchpad remain disjoint (`newSize + scratch <= newReserved`), `PreAlign` (`flatbuffer_builder.h:529-534`) aligns modularly, and `FlatBufferBuilder::Finish` (`flatbuffer_builder.h:1293-1318`) asserts single-shot `!finished`.
9. **M1 (`FLATBUFFERS-MUT-M1`):** Weakening `Verify<voffset_t>(vtableo)` to `Verify(vtableo, sizeof(voffset_t))` in `VerifyTableStart` drops 2-byte `vtableo` alignment enforcement.
10. **M2 (`FLATBUFFERS-MUT-M2`):** Dropping `VerifyTerminator(String(p, r.byte_width_))` for `FBT_STRING` in `flexbuffers::Verifier::VerifyRef` (`flexbuffers.h:2030-2031`) accepts truncated strings lacking the trailing `+1` terminator slot.

---

## 3. Five-Pillar Pure-`Init` Lean `4.37.0` Architecture & Exact Axiom Ledger

The Lean proof tree (`lean/lakefile.toml`, `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`) separates a **92-LOC** Tier-1 security specification (`lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean`, zero imports of Tier-2 models) from Tier-2 executable models (`560` LOC) and disjoint machine-checked proofs (`1,492` LOC), re-exporting `FlatBuffersCodeCert.BugInjection.All` from root `lean/FlatBuffersCodeCert.lean`.

### 3.1 Headline Soundness & Compositional Theorems

- **Pillar 1 (`VtableOffsetBounds`):** `FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableClean_sound`, `FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableAlignClean_sound`, `FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVtableField_subwindow_safe`, `FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbTableVtableSubwindowOk_sound`, `FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyOffsetsClean_sound`.
- **Pillar 2 (`ComplexityVectorBounds`):** `FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_sound`, `FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_tables_mono`, `FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbCheckComplexityClean_sound`, `FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbVerifyVectorClean_sound`.
- **Pillar 3 (`StringFlexVerifier`):** `FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyKeyClean_sound`, `FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbNulStringKeyClean_sound`, `FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexByteWidthValid_sound`, `FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyFlexClean_sound`, `FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexStringTermClean_sound`.
- **Pillar 4 (`RootPrefixBuilder`):** `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbVerifyRootClean_sound`, `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbSizePrefix_partition_safe`, `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderFinishSysClean_safe`, `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderHeadroomClean_sound`, `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_aligned_spans_disjoint`, `FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_reserved_align_mono`.
- **Pillar 5 (`Compositional`, `VectorSchema` & `BugInjection`):** `FlatBuffersCodeCert.Proofs.Compositional.flatbuffers_all_ten_tier1_specs_hold`, `FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_dual_tcb_dominance`, `FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_gaming_refuted`, `FlatBuffersCodeCert.Proofs.Compositional.fbBatchVtableZip_sound`, `FlatBuffersCodeCert.Proofs.Compositional.fbWirePrefix_and_ident_hygiene`, `FlatBuffersCodeCert.Proofs.Compositional.fbWitnessIds_pairwise_distinct`, `FlatBuffersCodeCert.Proofs.Compositional.fbCampaignSlots_all_pass`, `FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_length`, `FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_accept_count`, `FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_reject_count`, `FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_self_parity_200`, and `FlatBuffersCodeCert.BugInjection.all_ten_reversions_disproved`.

### 3.2 Exact Per-Module Public Theorem & Axiom Split (`lean/VerifyAxioms.lean`)

| Module | Public Theorems | Zero-Axiom `[]` | `[propext]` Only | `Classical.choice` / `Quot.sound` / `sorryAx` |
| :--- | :---: | :---: | :---: | :---: |
| `FlatBuffersCodeCert.Proofs.VtableOffsetBounds` | 9 | 3 | 6 | 0 |
| `FlatBuffersCodeCert.Proofs.ComplexityVectorBounds` | 6 | 4 | 2 | 0 |
| `FlatBuffersCodeCert.Proofs.StringFlexVerifier` | 6 | 4 | 2 | 0 |
| `FlatBuffersCodeCert.Proofs.RootPrefixBuilder` | 8 | 3 | 5 | 0 |
| `FlatBuffersCodeCert.Proofs.Compositional` | 8 | 5 | 3 | 0 |
| `FlatBuffersCodeCert.Spec.VectorSchema` | 6 | 4 | 2 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H1` | 5 | 5 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H2` | 5 | 5 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H3` | 4 | 4 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H4` | 5 | 5 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H5` | 8 | 8 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H6` | 6 | 6 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H7` | 8 | 8 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Historical.H8` | 7 | 7 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Mutants.M1` | 5 | 5 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection.Mutants.M2` | 5 | 5 | 0 | 0 |
| `FlatBuffersCodeCert.BugInjection` (`All`) | 1 | 1 | 0 | 0 |
| **Total Project-Owned (`VerifyAxioms.lean`)** | **102** | **82** | **20** | **0** |
| **Vendored Canon (`ConstellationCoreSingle.lean` v1.7.0)** | **344** | — | — | **0** |
| **Combined Public Theorems** | **446** | — | — | **0** |

### 3.3 `ConstellationCore v1.7.0` Canon Consumption (`PIN_VERIFIED`)

`lean/Vendor/ConstellationCoreSingle.lean` (`v1.7.0`, SHA-256 `f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b`, `265,672 B`, `5,968` raw lines / `4,806` code LOC) is consumed verbatim across `37` canon references in `rc trust-audit reuse-audit --require-core-pin --strict` (`0` duplicate candidates): `MemLayout` (`8`), `ByteSec` (`8`), `BugCert` (`7`), `CertComb` (`6`), `Protocol` (`5`), `WireJson` (`1`), `PairwiseWitness` (`1`), and `CryptoPrim` (`1`).

---

## 4. Live C++17 ASan+UBSan Parity & Upstream Fidelity Finding

`cpp_harness/golden_vectors_parity.cpp` compiles header-only under WSL2 Ubuntu `clang++ 18.1.3` with `-std=c++17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror -I third_party/flatbuffers/include` (`0` `extern "C"`, `0` CMake/Bazel). Across all **200** deterministic Lean-emitted vectors (`artifacts/golden_vectors.json`, `20` per invariant across `H1`–`H8` and `M1`–`M2`, `100` accept + `100` reject), live execution against `google/flatbuffers@v26.12.11` produces **200/200** exact matches (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`, `CLEAR_PUBLIC_PATCHED_UPSTREAM`).

**Live Upstream Fidelity Finding (`H7` Size-Prefixed Minimum Size):** During initial parity bring-up, vector `H7_R04` (`bufLen = 12`, `sizePrefixed = true`, `prefixVal = 8`, `rootOff = 4`) exposed a real semantic mismatch between an initial `16 <= bufLen` model assumption and live `verifier.h:202-262`. Because `VerifySizePrefixedBuffer` checks `Verify<uoffset_t>(0)` (`4 < 12`), `ReadScalar<uoffset_t>(buf_) + 4 <= size_` (`12 <= 12`), and `VerifyBufferFromStart(identifier, 4)` (`size_ >= FLATBUFFERS_MIN_BUFFER_SIZE = 12`), a 12-byte size-prefixed buffer carrying an empty 0-byte vtable is accepted by live `v26.12.11`, whereas `bufLen = 11` is rejected by `FLATBUFFERS_MIN_BUFFER_SIZE`. Both `FlatBuffersCodeCert.Spec.SecuritySpec.RootPrefixSpec` and `fbVerifyRootClean` were tightened to match exact upstream `verifier.h` semantics (`12 <= bufLen`), restoring `200/200` exact parity.

---

## 5. Isolated `TemporaryDirectory()` CVE-Reintroduction (`10/10 PASS_BUG_CAUGHT`)

Every reverse patch in `patches/{H1..H8,M1,M2}.diff` applies cleanly to unmodified `third_party/flatbuffers` via `git apply --check` and executes strictly inside a disposable `TemporaryDirectory()` copy (`scripts/run_cve_reintro.py`, `clean_baseline_passed = true`, `live_repo_unchanged = true`). All four multi-hunk slots (`H5`, `H6`, `H7`, `H8`) accumulate and confirm `2/2` violated clauses without early return:

| Slot | Disproof Theorem (`BugInjection/`) | Patch SHA-256 (prefix) | Runtime Verdict | Clauses Caught |
| :---: | :--- | :---: | :---: | :---: |
| **H1** | `FlatBuffersCodeCert.BugInjection.Historical.H1.buggy_not_safe` | `ce854ba360ad` | `PASS_BUG_CAUGHT` | `1/1` (`VerifyTableStart` OOB `vsize`) |
| **H2** | `FlatBuffersCodeCert.BugInjection.Historical.H2.buggy_not_safe` | `ada72f29c91f` | `PASS_BUG_CAUGHT` | `1/1` (`VerifyOffset` 32-bit wrap) |
| **H3** | `FlatBuffersCodeCert.BugInjection.Historical.H3.buggy_not_safe` | `8ab84a757cd9` | `PASS_BUG_CAUGHT` | `1/1` (`VerifyComplexity` `max_tables`) |
| **H4** | `FlatBuffersCodeCert.BugInjection.Historical.H4.buggy_not_safe` | `dcdc5b95ec64` | `PASS_BUG_CAUGHT` | `1/1` (`VerifyVector` mul overflow) |
| **H5** | `FlatBuffersCodeCert.BugInjection.Historical.H5.buggy_not_safe` | `612509345649` | `PASS_BUG_CAUGHT` | `2/2` (`VerifyString` + `VerifyKey`) |
| **H6** | `FlatBuffersCodeCert.BugInjection.Historical.H6.buggy_not_safe` | `cf0bf91b625a` | `PASS_BUG_CAUGHT` | `2/2` (`max_depth` + `reuse_tracker_`) |
| **H7** | `FlatBuffersCodeCert.BugInjection.Historical.H7.buggy_not_safe` | `be2d0ea3c79e` | `PASS_BUG_CAUGHT` | `2/2` (size-prefix + min-size `12`) |
| **H8** | `FlatBuffersCodeCert.BugInjection.Historical.H8.buggy_not_safe` | `a4dbb6e7bf07` | `PASS_BUG_CAUGHT` | `2/2` (scratch collision + double `Finish`) |
| **M1** | `FlatBuffersCodeCert.BugInjection.Mutants.M1.buggy_not_safe` | `7ab0b017c498` | `PASS_BUG_CAUGHT` | `1/1` (odd `vtableo` alignment) |
| **M2** | `FlatBuffersCodeCert.BugInjection.Mutants.M2.buggy_not_safe` | `a558d216eb46` | `PASS_BUG_CAUGHT` | `1/1` (`FBT_STRING` `VerifyTerminator`) |

---

## 6. Dual Anti-Goodhart TCB, Public HF Export & Disjoint Harbor `1.3` Seeds

- **Anti-Goodhart Dual TCB:** `92` Tier-1 LOC / `4,285` project-owned LOC = **2.1470%** (`<= 5.00%`, transitive Tier-1 closure = `92` LOC / `2.1470%`, `4,806` code LOC vendored canon strictly excluded from denominator; `9,091` full-repo LOC = `1.0120%`; `0`-LOC delta vs `rc trust-audit boundary`). See [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md).
- **Public HF Export (`artifacts/hf_bug_injection_export.json`):** `10` schema-homogeneous `v1.4` rows (`language: "cpp"`, `domain: "cpp_zero_copy_binary_verifier"`, `auto_embargo_latched: false`).
- **HF-Disjoint Harbor `1.3` Holdout Seeds (`artifacts/codecert_bench_seeds.json`):** `4` seeds (`seed-r1` `SizeVerifier::GetComputedSize`, `seed-r2` `flexbuffers::Verifier::VerifyKeys` 3-prefix underflow, `seed-r3` `VerifierTemplate::VerifyNestedFlatBuffer` min-size/policy guard, `seed-r4` `VerifyAlignmentRequirements` power-of-2 & `FLATBUFFERS_MAX_ALIGNMENT (32)`), passing read-only `audit_seeds.py --strict` with `0` HF overlaps.

---

## 7. References

1. FlatBuffers Contributors, "FlatBuffers: Memory Efficient Serialization Library (tag `v26.12.11`, commit `2dd7856f43061de02fae4f41470149fe108dd1b8`)," GitHub, 2026. https://github.com/google/flatbuffers/tree/v26.12.11
2. Leonardo de Moura and Sebastian Ullrich, "The Lean 4 Theorem Prover and Programming Language," in *Automated Deduction – CADE 28*, Lecture Notes in Artificial Intelligence, vol. 12699, pp. 625–635, Springer, 2021. https://doi.org/10.1007/978-3-030-79876-5_37
3. Konstantin Serebryany, Derek Bruening, Alexander Potapenko, and Dmitry Vyukov, "AddressSanitizer: A Fast Address Sanity Checker," in *Proceedings of the 2012 USENIX Annual Technical Conference (USENIX ATC 12)*, pp. 309–318, USENIX Association, 2012.
4. Leonardo de Moura and Nikolaj Bjørner, "Z3: An Efficient SMT Solver," in *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2008)*, Lecture Notes in Computer Science, vol. 4963, pp. 337–340, Springer, 2008. https://doi.org/10.1007/978-3-540-78800-3_24
5. Jordan D. Endres, "ConstellationCore v1.7.0: Pure-Init Lean 4.37.0 Shared Proof Canon," Zenodo, 2026. https://doi.org/10.5281/zenodo.25640207 (Concept DOI: https://doi.org/10.5281/zenodo.25448872)
6. Patrick Hayden, "passive-quantum-memory (Palomar minimal-import `Challenge.lean` and `formalization.yaml` convention)," GitHub, 2026. https://github.com/pmhayden/passive-quantum-memory
