#!/usr/bin/env python3
"""Hardened Anti-Goodhart Dual-TCB & static soundness auditor for FlatBuffersCodeCert.

Enforces:
  - 4-strata project-owned Dual-TCB (`Tier-1 <= 5.0%` strictly excluding vendored canon)
    plus 5-strata inclusive full-repo accounting (`+ lean/Vendor/ConstellationCoreSingle.lean`)
  - String/char/raw-literal-aware C++17, Lean 4, and Python (`tokenize`) scanners (zero file exemptions)
  - Zero `extern "C"` FFI boundary blocks in `cpp_harness/`
  - 14 hard-negative `--self-test` checks including `reject_cpp_comment_string_literal_mask`
    and `anti_goodhart_vendor_excluded`
"""

from __future__ import annotations

import argparse
import ast
import io
import json
import re
import sys
import tempfile
import tokenize
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_cve_reintro import classify_reintro_result  # noqa: E402

VENDOR_REL = "lean/Vendor/ConstellationCoreSingle.lean"
TIER1_REL = "lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean"

LEAN_FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")
CPP_EXTERN_C_RE = re.compile(r'\bextern\s+"')
PY_FORBIDDEN_NAMES = {"eval", "exec", "__import__"}

SKIP_DIRS = {
    ".git",
    ".lake",
    "third_party",
    "neg",
    "build",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
}

LEAN_CHAR_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n\r])|[^'\\\n\r])'"
)
CPP_RAW_PREFIX_RE = re.compile(r'(?:u8|u|U|L)?R"([^()\s\\]{0,16})\(')


def strip_lean_comments_and_strings(src: str, *, mask_strings: bool = True) -> str:
    """Strip Lean `--` and nested `/- ... -/` comments while preserving string/char boundaries."""
    out: list[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            lit = src[start:i]
            if mask_strings:
                out.append('"' + "".join("\n" if c == "\n" else " " for c in lit[1:-1]) + '"')
            else:
                out.append(lit)
            continue
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            m = LEAN_CHAR_RE.match(src, i)
            if m:
                out.append("' '" if mask_strings else m.group(0))
                i = m.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_cpp_comments_and_mask_literals(src: str, *, mask_strings: bool = True) -> str:
    """String/char/raw-literal-aware C++17 comment stripper (preserves line numbers)."""
    out: list[str] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        # C++11/17 raw string literal R"delim(...)delim"
        if ch in ("R", "u", "U", "L"):
            m_raw = CPP_RAW_PREFIX_RE.match(src, i)
            if m_raw and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
                delim = m_raw.group(1)
                close_seq = f'){delim}"'
                start = i
                i = m_raw.end()
                end_pos = src.find(close_seq, i)
                end_pos = n if end_pos == -1 else end_pos + len(close_seq)
                lit = src[start:end_pos]
                if mask_strings:
                    out.append('"' + "".join("\n" if c == "\n" else " " for c in lit) + '"')
                else:
                    out.append(lit)
                i = end_pos
                continue
        # Line comment `//`
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Block comment `/* ... */` (non-nested in C++17)
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i < n:
                if src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    i += 2
                    break
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        # Normal string literal `"..."`
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            lit = src[start:i]
            if mask_strings:
                out.append('"' + "".join("\n" if c == "\n" else " " for c in lit[1:-1]) + '"')
            else:
                out.append(lit)
            continue
        # Char literal `'...'` — skip C++14 digit separators (including hex `0xAB'CD`)
        if ch == "'":
            prev_is_ident = i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_")
            is_char_prefix = False
            if prev_is_ident:
                if i >= 2 and src[i - 2 : i] == "u8" and (i == 2 or not (src[i - 3].isalnum() or src[i - 3] == "_")):
                    is_char_prefix = True
                elif src[i - 1] in ("u", "U", "L") and (i == 1 or not (src[i - 2].isalnum() or src[i - 2] == "_")):
                    is_char_prefix = True
            if (not prev_is_ident) or is_char_prefix:
                start = i
                i += 1
                while i < n and src[i] != "\n":
                    if src[i] == "\\" and i + 1 < n:
                        i += 2
                    elif src[i] == "'":
                        i += 1
                        break
                    else:
                        i += 1
                lit = src[start:i]
                if mask_strings:
                    out.append("' '")
                else:
                    out.append(lit)
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_python_source(src: str) -> tuple[int, list[str]]:
    """Python AST + tokenize scanner: strip comments & true AST docstrings, flag forbidden calls."""
    tree = ast.parse(src)
    docstring_lines: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                s_ln = node.body[0].lineno
                e_ln = node.body[0].end_lineno or s_ln
                for row in range(s_ln, e_ln + 1):
                    docstring_lines.add(row)

    forbidden: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in PY_FORBIDDEN_NAMES:
                forbidden.append(f"L{node.lineno}:{node.func.id}()")

    code_lines: set[int] = set()
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        ttype, _, (srow, _), (erow, _), _ = tok
        if ttype in (
            tokenize.COMMENT,
            tokenize.NL,
            tokenize.NEWLINE,
            tokenize.INDENT,
            tokenize.DEDENT,
            tokenize.ENDMARKER,
            tokenize.ENCODING,
        ):
            continue
        for row in range(srow, erow + 1):
            if row not in docstring_lines:
                code_lines.add(row)
    return len(code_lines), sorted(forbidden)


def count_nonempty_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def audit_repository(repo: Path) -> dict[str, Any]:
    per_file: list[dict[str, object]] = []
    tier1_spec_loc = 0
    tier2_model_loc = 0
    verified_lean_loc = 0
    vendored_canon_loc = 0
    safe_host_loc = 0

    lean_forbidden_hits: list[str] = []
    cpp_extern_c_hits: list[str] = []
    py_forbidden_hits: list[str] = []

    for path in sorted(repo.rglob("*")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(repo).parts
        if any(p in SKIP_DIRS for p in rel_parts):
            continue
        rel = "/".join(rel_parts)
        suf = path.suffix
        if suf not in (".lean", ".cpp", ".cc", ".cxx", ".h", ".hpp", ".c", ".py"):
            continue
        raw = path.read_text(encoding="utf-8")

        if suf == ".lean":
            stripped = strip_lean_comments_and_strings(raw, mask_strings=True)
            loc = count_nonempty_lines(stripped)
            for ln_no, ln in enumerate(stripped.splitlines(), 1):
                m = LEAN_FORBIDDEN_RE.search(ln)
                if m:
                    lean_forbidden_hits.append(f"{rel}:L{ln_no}:{m.group(0)}")
            if rel == VENDOR_REL:
                stratum = "vendored_canon"
                vendored_canon_loc += loc
            elif rel == TIER1_REL:
                stratum = "tier1_security_spec"
                tier1_spec_loc += loc
            elif rel.startswith("lean/FlatBuffersCodeCert/Spec/"):
                stratum = "tier2_model"
                tier2_model_loc += loc
                verified_lean_loc += loc
            else:
                stratum = "disjoint_lean_proofs"
                verified_lean_loc += loc
            per_file.append({"path": rel, "lang": "lean", "stratum": stratum, "loc": loc})

        elif suf in (".cpp", ".cc", ".cxx", ".h", ".hpp", ".c"):
            stripped = strip_cpp_comments_and_mask_literals(raw, mask_strings=True)
            loc = count_nonempty_lines(stripped)
            safe_host_loc += loc
            for m in CPP_EXTERN_C_RE.finditer(stripped):
                ln_no = stripped.count("\n", 0, m.start()) + 1
                cpp_extern_c_hits.append(f"{rel}:L{ln_no}")
            per_file.append({"path": rel, "lang": "cpp", "stratum": "safe_host_cpp17", "loc": loc})

        elif suf == ".py":
            loc, bad = scan_python_source(raw)
            safe_host_loc += loc
            for hit in bad:
                py_forbidden_hits.append(f"{rel}:{hit}")
            per_file.append({"path": rel, "lang": "python", "stratum": "safe_host_python", "loc": loc})

    disjoint_proof_lean_loc = verified_lean_loc - tier2_model_loc
    project_owned_loc = tier1_spec_loc + tier2_model_loc + disjoint_proof_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_canon_loc

    tier1_ratio_pct = round((100.0 * tier1_spec_loc / project_owned_loc), 4) if project_owned_loc else 100.0
    full_repo_ratio_pct = round((100.0 * tier1_spec_loc / full_repo_loc), 4) if full_repo_loc else 100.0

    # Multi-hop BFS transitive Tier-1 import closure over project-owned Spec.* modules
    loc_by_path: dict[str, int] = {str(entry["path"]): int(str(entry["loc"])) for entry in per_file}
    visited_spec: set[str] = {TIER1_REL}
    queue: list[str] = [TIER1_REL]
    while queue:
        cur_rel = queue.pop(0)
        cur_path = repo / cur_rel
        if not cur_path.is_file():
            continue
        for imp in re.findall(
            r"(?m)^\s*import\s+(FlatBuffersCodeCert\.Spec\.[A-Za-z0-9_]+)\s*$",
            cur_path.read_text(encoding="utf-8"),
        ):
            imp_rel = "lean/" + imp.replace(".", "/") + ".lean"
            if imp_rel in loc_by_path and imp_rel not in visited_spec:
                visited_spec.add(imp_rel)
                queue.append(imp_rel)
    tier1_transitive_loc = sum(loc_by_path.get(r, 0) for r in visited_spec)
    tier1_transitive_pct = (
        round((100.0 * tier1_transitive_loc / project_owned_loc), 4) if project_owned_loc else 100.0
    )

    passed = (
        tier1_spec_loc > 0
        and tier1_ratio_pct <= 5.0
        and tier1_transitive_pct <= 5.0
        and not lean_forbidden_hits
        and not cpp_extern_c_hits
        and not py_forbidden_hits
        and (tier1_spec_loc + tier2_model_loc + disjoint_proof_lean_loc + safe_host_loc == project_owned_loc)
    )

    return {
        "schema_version": "flatbuffers-trust-boundary-v1",
        "repo_root": ".",
        "files_scanned": len(per_file),
        "anti_goodhart_vendor_excluded": True,
        "tier1_spec_loc": tier1_spec_loc,
        "tier2_model_loc": tier2_model_loc,
        "verified_lean_loc": verified_lean_loc,
        "disjoint_proof_lean_loc": disjoint_proof_lean_loc,
        "safe_host_loc": safe_host_loc,
        "project_owned_loc": project_owned_loc,
        "vendored_canon_loc": vendored_canon_loc,
        "full_repo_loc": full_repo_loc,
        "tier1_ratio_pct": tier1_ratio_pct,
        "full_repo_ratio_pct": full_repo_ratio_pct,
        "tier1_transitive_loc": tier1_transitive_loc,
        "tier1_transitive_pct": tier1_transitive_pct,
        "tier1_budget_pct": 5.0,
        "ffi_extern_c_count": len(cpp_extern_c_hits),
        "lean_forbidden_hits": lean_forbidden_hits,
        "cpp_extern_c_hits": cpp_extern_c_hits,
        "py_forbidden_hits": py_forbidden_hits,
        "passed": passed,
        "per_file": per_file,
    }


def run_self_tests() -> dict[str, Any]:
    """14 hard-negative scanner & classifier self-tests (zero tautological inline checks)."""
    checks: list[dict[str, object]] = []

    def rec(name: str, ok: bool, detail: str = "") -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    # 1. anti_goodhart_vendor_excluded: 500-LOC vendor CANNOT rescue a Tier-1 > 5% breach
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean/FlatBuffersCodeCert/Spec").mkdir(parents=True)
        (r / "lean/FlatBuffersCodeCert/Proofs").mkdir(parents=True)
        (r / "lean/Vendor").mkdir(parents=True)
        (r / TIER1_REL).write_text("\n".join(f"def s{i} : Prop := True" for i in range(20)) + "\n", encoding="utf-8")
        (r / "lean/FlatBuffersCodeCert/Proofs/P.lean").write_text("\n".join(f"theorem t{i} : True := trivial" for i in range(80)) + "\n", encoding="utf-8")
        (r / VENDOR_REL).write_text("\n".join(f"def v{i} : Nat := {i}" for i in range(500)) + "\n", encoding="utf-8")
        res = audit_repository(r)
        rec(
            "anti_goodhart_vendor_excluded",
            (not res["passed"]) and res["tier1_ratio_pct"] == 20.0 and res["full_repo_ratio_pct"] < 5.0,
            f"owned={res['tier1_ratio_pct']}% full={res['full_repo_ratio_pct']}%",
        )

    # 2. reject_zero_tier1_loc
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean/FlatBuffersCodeCert/Proofs").mkdir(parents=True)
        (r / "lean/FlatBuffersCodeCert/Proofs/P.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
        res = audit_repository(r)
        rec("reject_zero_tier1_loc", (not res["passed"]) and res["tier1_spec_loc"] == 0)

    # 3. reject_silent_pass_mirage_rc0 (even when stdout echoes WITNESS_*)
    v1, ok1 = classify_reintro_result(0, "WITNESS_H1_VTABLE_OOB_SIZE", "WITNESS_H1_VTABLE_OOB_SIZE")
    rec("reject_silent_pass_mirage_rc0", v1 == "FAIL_SILENT_PASS_MIRAGE" and not ok1, v1)

    # 4. reject_compile_error_spoofing_witness
    v2, ok2 = classify_reintro_result(2, "error: WITNESS_H1_VTABLE_OOB_SIZE COMPILE_ERROR_NOT_WITNESS", "WITNESS_H1_VTABLE_OOB_SIZE")
    rec("reject_compile_error_spoofing_witness", v2 == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not ok2, v2)

    # 5. accept_real_witness_failure
    v3, ok3 = classify_reintro_result(1, "WITNESS_H2_UOFFSET_WRAPAROUND: accepted 0xFFFFFFF0\n", "WITNESS_H2_UOFFSET_WRAPAROUND")
    rec("accept_real_witness_failure", v3 == "PASS_BUG_CAUGHT" and ok3, v3)

    # 6. reject_cpp_comment_string_literal_mask (`"/*"` inside C++ string MUST NOT swallow trailing `extern "C"`)
    s6 = strip_cpp_comments_and_mask_literals('const char* p = "/*"; extern "C" void backdoor();\n', mask_strings=True)
    rec("reject_cpp_comment_string_literal_mask", bool(CPP_EXTERN_C_RE.search(s6)), s6.strip())

    # 7. reject_cpp_char_quote_mask (`'"'` char literal MUST NOT open a string masking trailing `extern "C"`)
    s7 = strip_cpp_comments_and_mask_literals('char q = \'"\'; extern "C" int hook();\n', mask_strings=True)
    rec("reject_cpp_char_quote_mask", bool(CPP_EXTERN_C_RE.search(s7)), s7.strip())

    # 8. reject_cpp_raw_string_mask (`R"(/*)"` raw string MUST NOT swallow trailing `extern "C"`)
    s8 = strip_cpp_comments_and_mask_literals('const char* r = R"(/*)"; extern "C" int raw_hook();\n', mask_strings=True)
    rec("reject_cpp_raw_string_mask", bool(CPP_EXTERN_C_RE.search(s8)), s8.strip())

    # 9. reject_lean_sorry_after_dash_string_literal (same line!)
    s9 = strip_lean_comments_and_strings('def bad : String := "https://example.com -- not a comment" ++ sorry\n', mask_strings=True)
    rec("reject_lean_sorry_after_dash_string_literal", bool(LEAN_FORBIDDEN_RE.search(s9)))

    # 10. reject_lean_char_quote_and_primed_ident
    s10a = strip_lean_comments_and_strings("def c := '\"'; def bad := sorry\n", mask_strings=True)
    s10b = strip_lean_comments_and_strings("theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n", mask_strings=True)
    rec(
        "reject_lean_char_quote_and_primed_ident",
        bool(LEAN_FORBIDDEN_RE.search(s10a)) and bool(LEAN_FORBIDDEN_RE.search(s10b)),
    )

    # 11. reject_python_eval_after_string_literal
    _, py_bad = scan_python_source('x = "eval(1)"\ny = eval("2")\n')
    rec("reject_python_eval_after_string_literal", len(py_bad) == 1 and "eval()" in py_bad[0], str(py_bad))

    # 12. reject_lean_axiom_in_tier1_security_spec (zero file exemptions)
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean/FlatBuffersCodeCert/Spec").mkdir(parents=True)
        (r / "lean/FlatBuffersCodeCert/Proofs").mkdir(parents=True)
        (r / TIER1_REL).write_text("axiom backdoor : False\n", encoding="utf-8")
        (r / "lean/FlatBuffersCodeCert/Proofs/P.lean").write_text("\n".join(f"theorem t{i} : True := trivial" for i in range(40)) + "\n", encoding="utf-8")
        res = audit_repository(r)
        rec(
            "reject_lean_axiom_in_tier1_security_spec",
            (not res["passed"]) and any("SecuritySpec.lean" in h and "axiom" in h for h in res["lean_forbidden_hits"]),
            str(res["lean_forbidden_hits"]),
        )

    # 13. reject_cpp_multiline_extern_c (`extern\n"C"` across newline or block comment)
    s13 = strip_cpp_comments_and_mask_literals('extern /* bridge\n*/\n"C" void sneaky();\n', mask_strings=True)
    rec("reject_cpp_multiline_extern_c", bool(CPP_EXTERN_C_RE.search(s13)), s13.replace("\n", " ").strip())

    # 14. reject_cpp_hex_digit_separator_mask (`0xAB'CD` MUST NOT open a char literal masking `extern "C"`)
    s14 = strip_cpp_comments_and_mask_literals('unsigned x = 0xAB\'CD; extern "C" void hex_hook();\n', mask_strings=True)
    rec("reject_cpp_hex_digit_separator_mask", bool(CPP_EXTERN_C_RE.search(s14)), s14.strip())

    passed = all(c["ok"] for c in checks)
    return {
        "schema_version": "flatbuffers-trust-audit-selftest-v1",
        "total": len(checks),
        "passed_count": sum(1 for c in checks if c["ok"]),
        "passed": passed,
        "checks": checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="FlatBuffersCodeCert Dual-TCB trust auditor")
    sub = parser.add_subparsers(dest="cmd")

    p_b = sub.add_parser("boundary", help="Run Dual-TCB boundary audit")
    p_b.add_argument("--repo", default=".")
    p_b.add_argument("--self-test", action="store_true")
    p_b.add_argument("--write", default="")
    p_b.add_argument("--pretty", action="store_true")

    p_st = sub.add_parser("self-test", help="Run hard-negative scanner self-tests")
    p_st.add_argument("--pretty", action="store_true")

    args = parser.parse_args()
    if args.cmd == "self-test":
        out = run_self_tests()
        print(json.dumps(out, indent=2 if args.pretty else None))
        return 0 if out["passed"] else 1

    repo = Path(getattr(args, "repo", ".")).resolve()
    rep = audit_repository(repo)
    if getattr(args, "self_test", False):
        st = run_self_tests()
        rep["self_test"] = st
        rep["passed"] = bool(rep["passed"] and st["passed"])
    txt = json.dumps(rep, indent=2 if getattr(args, "pretty", False) else None) + "\n"
    write = getattr(args, "write", "")
    if write:
        Path(write).write_text(txt, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(txt)
    return 0 if rep["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
