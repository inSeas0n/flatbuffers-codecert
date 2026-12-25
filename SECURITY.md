# Security & Defensive Disclosure Policy (`flatbuffers-codecert`)

This repository (`flatbuffers-codecert`) is an independent personal formal verification and defensive regression-testing artifact targeting the already-patched release **`google/flatbuffers` `v26.12.11`** (commit `2dd7856f43061de02fae4f41470149fe108dd1b8`, released `2026-12-12`, `Apache-2.0`).

## Scope & Defensive-Only Invariants

- **Already-Patched Historical Bug Classes (`H1`–`H8`) & Structural Mutants (`M1`–`M2`):** All eight historical verifier, FlexBuffers, and builder bug classes modeled in `lean/FlatBuffersCodeCert/BugInjection/Historical/` (`H1` PR #7018/#7438/#8957, `H2` PR #7304/CVE-2026-116734 class, `H3` `VerifyComplexity` DAG/cycle ceilings, `H4` PR #7304/#7490/#9081 class, `H5` PR #9072/#7438, `H6` PR #6977/5a0c3366/d8b7041d/f8148b8d, `H7` PR #7440/#7957/#9196 class, `H8` e5fc3b16/PR #7883/#8591) were **already patched upstream** prior to `v26.12.11`.
- **Explicit Exclusion of Open Upstream Issues:** Zero payloads, witnesses, or harness vectors target open upstream issues `#9074` or `#9193`.
- **Live Upstream Audit Status:** `CLEAR_PUBLIC_PATCHED_UPSTREAM` (`0` unpatched live ASan/UBSan violations on unmodified `v26.12.11`, `200/200` `PASS_EXACT_PARITY`, `auto_embargo_latched = false`, `zero_day_embargo_triggered = false`).
- **Zero Exploit Tooling:** All `BugInjection/` witnesses and `cpp_harness/golden_vectors_parity.cpp` tests execute strictly in-memory against header-only verifier and builder APIs; no weaponized payloads or remote attack tooling are authored or distributed.

## Coordinated Disclosure Latch for Any Newly Discovered Defect

If running this verification suite against any pinned or newer `google/flatbuffers` revision unexpectedly triggers an ASan/UBSan violation or parity failure (`auto_embargo_latched == true` or `zero_day_embargo_triggered == true`):

1. **Halt publication immediately** (`0` public HF rows, `0` remotes, `0` `git push`, `0` public GitHub issues).
2. **Report privately to Google / FlatBuffers maintainers** through official coordinated disclosure channels:
   - Google Vulnerability Reward Program (VRP) / Bug Hunters portal: `https://bughunters.google.com/`
   - Upstream repository security policy: `https://github.com/google/flatbuffers/blob/master/SECURITY.md`
   - Upstream repository: `https://github.com/google/flatbuffers`
3. **Hold all remediation diffs and witnesses under strict local embargo** until coordinated upstream remediation concludes.

## Independence Statement

Authored by **Jordan D. Endres** (`jdendres93@gmail.com`, ORCID `https://orcid.org/0009-0007-1081-324X`, `https://jordanendres.com`) with AI assistance from Antigravity (`Gemini 4 Neon (XHigh)`). Independent personal research; not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or the FlatBuffers maintainers.
