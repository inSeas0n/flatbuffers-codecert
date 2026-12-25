# Trusted Computing Base & Modeling Boundary Audit (`FlatBuffersCodeCert v1.0.0`)

This document freezes the exact Anti-Goodhart Dual-TCB accounting, scanner hardening, live C++17 ASan+UBSan harness mechanics, and explicit modeling boundaries for `flatbuffers-codecert` targeting `google/flatbuffers@v26.12.11` (`2dd7856f43061de02fae4f41470149fe108dd1b8`, Apache-2.0).

---

## 1. Anti-Goodhart Dual-TCB Summary (55 Scanned Files, `0`-LOC Delta vs. `rc`)

`scripts/trust_audit.py` enforces the `<= 5.0%` Tier-1 specification budget strictly over the **4-strata project-owned denominator** (`anti_goodhart_vendor_excluded = true`), preventing verbatim vendored `ConstellationCoreSingle.lean` (`4,806` code LOC) from diluting the human-audit ratio.

| Stratum | Scope | Files | Code LOC | Share of Project-Owned (`4,285`) | Share of Full Repo (`9,091`) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **Stratum 1: Tier-1 Security Spec** | `lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean` | 1 | **92** | **2.1470%** (`<= 5.00%`) | 1.0120% |
| **Stratum 2: Tier-2 Models** | `lean/FlatBuffersCodeCert/Spec/{VtableOffsetBounds,ComplexityVectorBounds,StringFlexVerifier,RootPrefixBuilder,VectorSchema}.lean` | 5 | **560** | 13.0688% | 6.1599% |
| **Stratum 3: Disjoint Lean Proofs** | `lean/FlatBuffersCodeCert/{Proofs/*,BugInjection/*}`, root, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors` | 40 | **1,492** | 34.8191% | 16.4118% |
| **Stratum 4: Safe Host (C++17 + Python)** | `cpp_harness/golden_vectors_parity.cpp` (`914` LOC, `0` `extern "C"`) + `scripts/*.py` + `tests/*.py` (`1,227` LOC) | 8 | **2,141** | 49.9650% | 23.5508% |
| **Project-Owned Subtotal (4-Strata)** | **Anti-Goodhart Denominator (`1 + 2 + 3 + 4`)** | **54** | **4,285** | **100.0000%** | 47.1345% |
| **Stratum 5: Vendored Canon (Excluded)** | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.7.0`, SHA-256 `f1261bfb6b39d711...`) | 1 | **4,806** | *Excluded* | 52.8655% |
| **Full-Repo Total (5-Strata)** | **All audited `.lean`, `.cpp`, `.py` files (`third_party/` & `neg/` excluded)** | **55** | **9,091** | — | **100.0000%** |

- **Transitive Tier-1 Import Closure:** `Spec/SecuritySpec.lean` imports strictly `Vendor.ConstellationCoreSingle` (`0` Tier-2 `Spec/*` imports; multi-hop BFS closure in `scripts/trust_audit.py`), so the transitive Tier-1 import closure equals `92` LOC (**2.1470%** `<= 5.00%`).
- **Exact Reconciliation with `rc trust-audit boundary`:** `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg` reports `files_scanned = 55`, `total_loc = 9,091`, `machine_verified_loc = 6,950` (`92 + 560 + 1,492 + 4,806`), `safe_host_loc = 2,141`, `boundary_loc = 0`, `beta_audit = 0.0000%`, `sorry_count = 0` — an exact **`0`-LOC delta** across every stratum.

---

## 2. Per-Module Tier-2 & Host LOC Breakdown (`artifacts/trust_boundary_report.json`)

| File | Language | Stratum | Code LOC |
| :--- | :---: | :--- | :---: |
| `lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean` | Lean 4 | `tier1_security_spec` | 92 |
| `lean/FlatBuffersCodeCert/Spec/VtableOffsetBounds.lean` | Lean 4 | `tier2_model` | 45 |
| `lean/FlatBuffersCodeCert/Spec/ComplexityVectorBounds.lean` | Lean 4 | `tier2_model` | 54 |
| `lean/FlatBuffersCodeCert/Spec/StringFlexVerifier.lean` | Lean 4 | `tier2_model` | 54 |
| `lean/FlatBuffersCodeCert/Spec/RootPrefixBuilder.lean` | Lean 4 | `tier2_model` | 110 |
| `lean/FlatBuffersCodeCert/Spec/VectorSchema.lean` | Lean 4 | `tier2_model` | 297 |
| `cpp_harness/golden_vectors_parity.cpp` | C++17 | `safe_host_cpp17` | 914 |
| `scripts/audit_live_flatbuffers.py` | Python | `safe_host_python` | 77 |
| `scripts/build_comparator.py` | Python | `safe_host_python` | 76 |
| `scripts/run_cpp_witness.py` | Python | `safe_host_python` | 90 |
| `scripts/run_cve_reintro.py` | Python | `safe_host_python` | 121 |
| `scripts/trust_audit.py` | Python | `safe_host_python` | 419 |
| `scripts/verify_all.py` | Python | `safe_host_python` | 149 |
| `tests/test_flatbuffers_codecert.py` | Python | `safe_host_python` | 295 |

---

## 3. Hardened Scanner & 14/14 Hard-Negative Self-Tests

`scripts/trust_audit.py` audits **every** `.lean`, `.cpp`/`.h`, and `.py` file with zero file exemptions using:
1. A nested-comment, string-literal, and single-line char-literal-aware Lean lexer (preserving primed identifiers such as `s'`).
2. A string/char/C++11-raw-string/C++14-hex-digit-separator-aware C++17 comment stripper running multi-line `extern\s+"` scans (`ffi_extern_c_count == 0`).
3. A Python `ast.parse` + `tokenize` scanner stripping only true AST module/class/function docstrings and rejecting `eval()`/`exec()`/`__import__()`.

All `14/14` hard-negative `--self-test` checks pass, including `anti_goodhart_vendor_excluded`, `reject_zero_tier1_loc`, `reject_silent_pass_mirage_rc0`, `reject_compile_error_spoofing_witness`, `accept_real_witness_failure`, `reject_cpp_comment_string_literal_mask`, `reject_cpp_char_quote_mask`, `reject_cpp_raw_string_mask`, `reject_lean_sorry_after_dash_string_literal`, `reject_lean_char_quote_and_primed_ident`, `reject_python_eval_after_string_literal`, `reject_lean_axiom_in_tier1_security_spec`, `reject_cpp_multiline_extern_c`, and `reject_cpp_hex_digit_separator_mask`.

---

## 4. Separation of Parameterized Parity vs. Unmodified `TempDir` CVE-Reintro

Following the C++ harness transparency rule, we explicitly separate parity calibration from unmodified `TemporaryDirectory()` CVE-reintro execution:

- **Header-Only Compilation Surface (Single TU, Zero Macro Hacks):** Both parity (`--mode parity`) and CVE-reintro (`--mode cve-witness`) compile `cpp_harness/golden_vectors_parity.cpp` directly against `-I third_party/flatbuffers/include` (`flatbuffers/flatbuffers.h` + `flatbuffers/flexbuffers.h`) with `clang++ -std=c++17 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror`. Zero `#define private public`, zero `#undef SIZE_MAX`, zero `extern "C"` blocks, and zero CMake/Bazel builds are used anywhere in the repository.
- **Direct Structural Parity Dispatch (Zero Predicate Mirroring):** `EvalH6` dispatches strictly by structural wire mode `(flag1, flag2)` (direct raw wire encoding of exact `(buf_len, bw, fbt_type, ref_off, rel_off)` with zero validity-condition branching, exact `3*depth + 1` nested recursion, exact `11`-byte reuse alias, and exact `39`-byte shared DAG). `EvalH7` cross-checks accepted buffers against live `flatbuffers::SizeVerifier`. `EvalH8` verifies exact `vd.capacity() == expected_new_res` parity with Lean's `fbBuilderAllocClean` and stays strictly separated from Holdout Seed `S4` (`VerifyAlignmentRequirements`).
- **Parameterized `Verifier::Options` & Forked Assertion Probes (Parity Mode):** For `H3` (`max_depth`, `max_tables`) and `H4` (`max_size`), parity mode sets public `flatbuffers::Verifier::Options` fields directly. For `H8`, because `FlatBufferBuilder::Finish` (`FLATBUFFERS_ASSERT(!finished)`) and `vector_downward::ensure_space` (`FLATBUFFERS_ASSERT(size() < max_size_)`) abort via `SIGABRT` rather than returning `bool`, `ProbeDoubleFinishAllowedInChild` and `ProbeVectorDownwardInChild` execute live unmodified `FlatBufferBuilder`/`vector_downward` instances inside forked child processes with full per-vector parameterization.
- **Unmodified `TempDir` CVE-Reintro Witnesses (`10/10`) & LP64-to-ILP32 Narrowing Disclosure:** Each `patches/{H1..H8,M1,M2}.diff` patches strictly the copied `third_party/flatbuffers/include/flatbuffers/*.h` header(s) inside a fresh `TemporaryDirectory()`. On our x86_64 LP64 host (`sizeof(size_t) == 8`), `H2.diff` (`static_cast<OffsetT>(start + o)`) and `H4.diff` (`static_cast<LenT>(sizeof(LenT) + elem_size * size)`) explicitly narrow the intermediate offset/byte-size expression to 32-bit `uoffset_t` to reproduce the historical 32-bit/ILP32 wrap-around vulnerability class on a 64-bit host without altering host pointer width.

---

## 5. Modeling Boundaries & Explicit Assumptions

1. **LP64 Little-Endian Target ABI:** Live parity and CVE-reintro execute on x86_64 LP64 Linux (`WSL2 Ubuntu`, `sizeof(size_t) == 8`, `sizeof(uoffset_t) == 4`, `sizeof(soffset_t) == 4`, `sizeof(voffset_t) == 2`, `FLATBUFFERS_LITTLEENDIAN == 1`). Big-endian byte-swapping paths and 64-bit `uoffset64_t` (`Offset64`) extensions are outside this v1.0.0 scope.
2. **Power-of-Two Alignment & Offset Precondition Abstractions:** `BuilderHeadroomSpec` states `0 < minAlign` and `0 < align` over `ConstellationCore.MemLayout.alignPad`, whereas C++ `vector_downward.h:284` and `base.h:455` (`PaddingBytes`) implement alignment via bitmask `&(align - 1)` equivalent to `alignPad` strictly when `minAlign` and `align` are powers of two (`isPow2Nat`, enforced by `FlatBufferBuilder` alignment invariants and all live vectors). In `VtableOffsetBounds.lean`, `fbVerifyOffsetsClean` models the signed `soffset_t` delta bounds and `VerifyOffset` anti-wraparound while abstracting the 4-byte `tableo`/`start` and 2-byte `vtableo` alignment checks enforced separately by `fbVerifyVtableClean`/`fbVerifyVtableAlignClean`.
3. **Generated Table Schema Scope:** `MinimalTable` models the `flatc`-generated `VerifyTableStart(v) && v.EndTable()` contract directly over `flatbuffers::Table`. Schema-specific codegen (`flatc`), unions, reflection (`idl_parser.cpp`), and gRPC stubs are outside v1.0.0 scope.
4. **Host Allocator & C++ Runtime Assumptions:** Lean models formalize exact arithmetic, alignment, slice containment, NUL-termination, and state-machine invariants under `Nat`/`Int` semantics; `clang++ 18.1.3`, libc `malloc`/`memcpy`, and ASan/UBSan runtimes are part of the execution TCB.
5. **Defensive-Only Exclusion:** Open upstream issues `#9074` and `#9193` are explicitly excluded from all payloads and test vectors; all `H1`–`H8` witnesses strictly cover already-patched guards in `v26.12.11`.
