# Independent Blind Deep Review Report (`flatbuffers-codecert v1.0.0`)

**Target Repository:** `flatbuffers-codecert` (`v1.0.0`, targeting read-only `third_party/flatbuffers` pinned at `google/flatbuffers@v26.12.11`, commit `2dd7856f43061de02fae4f41470149fe108dd1b8`, Apache-2.0)  
**Review Protocol:** Independent fresh-context read-only blind audit across 5 axes (Lean `4.37.0` soundness & axioms, live C++17 ASan+UBSan parity & isolated `TemporaryDirectory()` CVE-reintro fidelity, Anti-Goodhart Dual-TCB & scanner hardening, HF/Harbor disjointness, and cross-artifact numerical/UX/CI consistency).  
**Round-1 Verdict:** `NEEDS_REVISION` (`0` Critical · `2` High · `5` Medium · `5` Low · `2` Info)  
**Round-2 Verdict:** **`PASS`** (`0` Critical · `0` High · `0` Medium · `1` Low · `1` Info; residual non-blocking `[L-R2-1]` docstring/comment update applied prior to final seal)

---

## 1. Round-1 Finding Remediation Matrix (All 12 Findings Independently Verified Closed in Round 2)

| ID | Round-1 Severity | Scope | Round-2 Verification Result |
| :---: | :---: | :--- | :--- |
| **H-1** | High | `cpp_harness/golden_vectors_parity.cpp` (`EvalH6`) & `lean/FlatBuffersCodeCert/Spec/VectorSchema.lean` (`h6Vectors`) | **CLOSED.** Replaced the 9-branch predicate-mirroring `if`-chain with pure 4-mode structural dispatch `(flag1, flag2)` (`L474-514`). Mode `(false, false)` encodes `(buf_len, bw, fbt_type, ref_off, rel_off)` directly into a `buf_len`-byte FlexBuffer with zero validity-condition branching; modes `(false, true)` (`13`/`25`/`193`/`196 B`), `(true, false)` (`11 B`), and `(true, true)` (`39 B`) enforce exact `fb.size() == buf_len`. All 20 `h6Vectors` are wire-realizable (`H6_R02` exercises `bufLen = 9, bw = 8`). |
| **H-2** | High | `cpp_harness/golden_vectors_parity.cpp` (`EvalH8`) & `lean/FlatBuffersCodeCert/Spec/RootPrefixBuilder.lean` | **CLOSED.** Parameterized `ProbeDoubleFinishAllowedInChild(init_size, old_size, req_len, align, size_prefixed)` (`L314-345`) across 5 distinct builder configurations (`H8_R01..H8_R05`); replaced non-finished checks with `ProbeVectorDownwardInChild` (`L349-400`) verifying exact `vd.capacity() == expected_new_res` (`p9`) across `H8_A01..H8_A10` (removing the `ensure_space(1)` workaround via `H8_A06` `old_res = 0`) and live `FLATBUFFERS_ASSERT(size() < max_size_)` rejection on `H8_R06..H8_R10`. |
| **M-1** | Medium | `lean/FlatBuffersCodeCert/Spec/{SecuritySpec,StringFlexVerifier}.lean` & `Proofs/StringFlexVerifier.lean` | **CLOSED.** Added `bw + 2 ≤ bufLen` (`flexbuffers.h:2057` `end - buf_ >= byte_width`) and `refOff + bw ≤ bufLen` to `FlexVerifierSpec`, `fbVerifyFlexClean`, `fbVerifyFlexReverted`, and `fbVerifyFlexClean_sound`, updated `H6/Disproof.lean`, and locked `H6_R02` (`9 B, bw = 8`) in live parity. |
| **M-2** | Medium | `scripts/trust_audit.py` (`L167-177`, `L290-292`, `L454-460`) | **CLOSED.** Switched `CPP_EXTERN_C_RE` to full-buffer `finditer(stripped)` catching multi-line `extern\n"C"` / `extern /*...*/\n"C"`, fixed C++14 hex digit separator handling (`0xAB'CD`) while preserving `u8'`/`u'`/`U'`/`L'` char literals, and added `reject_cpp_multiline_extern_c` and `reject_cpp_hex_digit_separator_mask` (`14/14` self-tests locked in `tests/test_flatbuffers_codecert.py:145`). |
| **M-3** | Medium | `lean/FlatBuffersCodeCert/Spec/*.lean`, `Proofs/ComplexityVectorBounds.lean`, `docs/REPORT.md` | **CLOSED.** Re-checked every `*.h:line` citation against pinned `third_party/flatbuffers/include/flatbuffers/{verifier,flexbuffers,vector_downward,flatbuffer_builder,base}.h`; all 14 shifted ranges now match `v26.12.11`. |
| **M-4** | Medium | `docs/TRUSTED_BASE.md` §4, `BugInjection/Historical/{H2,H4}/README.md`, `cpp_harness/golden_vectors_parity.cpp:827-843` | **CLOSED.** LP64-to-ILP32 narrowing casts (`static_cast<OffsetT>` / `static_cast<LenT>`) in `patches/H2.diff` and `patches/H4.diff` are explicitly disclosed in `docs/TRUSTED_BASE.md` §4 and `H2`/`H4` `README.md`. `RunCveWitnessMode("H5")` Clause 1 now checks both `H5/Witness.lean` (`str_len = 16`, EOF `end = 32`) and `str_len = 15` (`end = 31`, `0x41`). |
| **M-5** | Medium | `cpp_harness/golden_vectors_parity.cpp:707-725` (`RunParityMode`) | **CLOSED.** Enforces `nondegenerate = (vx > 0.0 && vy > 0.0)` and `exact_r_one = nondegenerate && std::fabs(pearson_r - 1.0) < 1e-12` inside both `passed` and `"pearson_r"` JSON output. |
| **L-1** | Low | `lean/FlatBuffersCodeCert/Proofs/ComplexityVectorBounds.lean:101-103` | **CLOSED.** Updated `fbVerifyVectorClean_sound` docstring to match the actual `fb_mul_lt_of_lt_div` proof accurately. |
| **L-2** | Low | `docs/TRUSTED_BASE.md` §5 | **CLOSED.** Explicitly documented power-of-two `PaddingBytes` / bitmask alignment and offset alignment precondition abstractions. |
| **L-3** | Low | `scripts/trust_audit.py:315-330` | **CLOSED.** Upgraded Tier-1 import closure to multi-hop BFS over `lean/FlatBuffersCodeCert/Spec/*.lean`. |
| **L-4** | Low | `lean/FlatBuffersCodeCert/Spec/RootPrefixBuilder.lean` & `cpp_harness/golden_vectors_parity.cpp` | **CLOSED.** Removed `VerifyAlignmentRequirements` from `fbCheckBuilderClean` and `EvalH8`, restoring strict separation from Holdout Seed `S4` (`seed-r4-flatbuffers-verify-alignment-requirements`). |
| **L-5** | Low | `.github/workflows/ci.yml:48-52` | **CLOSED.** Added `ty` installation and `ty check scripts/ tests/` to CI; verified `ty check scripts/ tests/` exits `0` (`All checks passed!`). |

---

## 2. Independent Round-2 Cross-Artifact & Regression Audit

All live read-only checks passed with zero regressions:

- **Pure-`Init` Lean `4.37.0` Soundness & Axioms:** `102` project-owned public theorems (`82 []`, `20 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`), `44` `lean/Challenge.lean` pins (`28 []`, `16 [propext]`), `25` headline `example`s, `8/8` lowercase failing `lean/neg/neg_01..08.lean`, `0` Tier-2 imports or `ite`-in-`Prop` in `lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean`.
- **`ConstellationCore v1.7.0` Reuse Audit:** `rc trust-audit reuse-audit --require-core-pin --strict` passed (`PIN_VERIFIED`, `37` canon refs across `MemLayout`/`ByteSec`/`BugCert`/`CertComb`/`Protocol`/`WireJson`/`PairwiseWitness`/`CryptoPrim`, `0` duplicate candidates, SHA-256 `f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b`).
- **Dual Anti-Goodhart TCB Synchronization (`0`-LOC Delta vs `rc`):** Verified `92` Tier-1 LOC / `4,285` project-owned LOC = **`2.1470%`** (`<= 5.00%`; Tier-2 `560`, Disjoint Proofs `1,492`, Safe Host `2,141` = `914` C++ + `1,227` Python; Vendored Canon `4,806` excluded; Full-Repo `9,091` LOC = `1.0120%`; `machine_verified_loc = 6,950`; `boundary_loc = 0`; `14/14` self-tests) synchronized across `artifacts/trust_boundary_report.json`, `artifacts/rc_trust_boundary_receipt.json`, `artifacts/verify_all_report.json`, `README.md`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `formalization.yaml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `llms.txt`, `assets/hero-light.svg`, and `assets/hero-dark.svg`.
- **Live Parity, CVE-Reintro, Linters & Checksums:**
  - `artifacts/parity_report.json`: `200/200` (`100` accept / `100` reject, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`, `CLEAR_PUBLIC_PATCHED_UPSTREAM`).
  - `artifacts/cve_reintro_report.json`: `10/10 PASS_BUG_CAUGHT` (`clean_baseline_passed = true`, `live_repo_unchanged = true`, `2/2` clauses caught on `H5`–`H8`).
  - `pytest tests/test_flatbuffers_codecert.py -v`: `11/11 PASSED`.
  - `ruff check scripts/ tests/` & `ty check scripts/ tests/`: `0` diagnostics.
  - `scripts/trust_audit.py self-test`: `14/14 PASSED`.
  - UX & hygiene budgets: `llms.txt` = `2,411 B <= 2,560 B`; `AGENTS.md` = `2,038 B <= 2,048 B`; `README.md` max prose paragraph = `51` words (`<= 100`); `100%` UTF-8 LF (no BOM); `0` host-path leaks; `0` unallowlisted slugs; defensive-only exclusion of open upstream issues `#9074` and `#9193` maintained.

---

## 3. Residual Findings & Pre-Seal Closure

### [L-R2-1] Stale `"12"` Self-Test Count in Internal Python Docstrings/Comments (Non-Blocking Low — Closed Pre-Seal)
- **Location:** `scripts/trust_audit.py:9, 372` and `scripts/verify_all.py:9, 90`
- **Detail:** Four internal Python docstrings/comments still referenced `"12 hard-negative"` / `"12 self-tests"` while executing and asserting `14/14` self-tests.
- **Resolution:** Updated `"12"` to `"14"` in those four docstring/comment lines prior to final `SHA256SUMS.txt` generation and local commit (zero code-LOC or behavior change).

### [I-R2-1] Final Verdict
- With `0` Critical, `0` High, and `0` Medium findings remaining, `flatbuffers-codecert v1.0.0` clears the Round-2 Blind Deep Review with verdict **`PASS`**.
