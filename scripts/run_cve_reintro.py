#!/usr/bin/env python3
"""Isolated TemporaryDirectory() CVE-reintroduction runner for FlatBuffersCodeCert.

Applies each surgical reverse patch (`patches/{H1..H8,M1,M2}.diff`) strictly inside
a disposable `TemporaryDirectory()` copy so the live repository and read-only
`third_party/flatbuffers/` are never mutated (`live_repo_unchanged == true`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_cpp_witness import run_cpp_harness  # noqa: E402


def classify_reintro_result(rc: int, combined: str, expected_token: str) -> tuple[str, bool]:
    """Fail-closed classifier shared by production CVE-reintro runner and trust_audit self-tests."""
    if rc == 0:
        return ("FAIL_SILENT_PASS_MIRAGE", False)
    if (
        "COMPILE_ERROR_NOT_WITNESS" in combined
        or "error: " in combined
        or "fatal error:" in combined
    ):
        return ("FAIL_COMPILE_ERROR_NOT_WITNESS", False)
    if expected_token and expected_token in combined:
        return ("PASS_BUG_CAUGHT", True)
    return ("FAIL_MISSING_WITNESS_TOKEN", False)


def _snapshot_tree_mtimes(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    skip = {".git", ".lake", "build", "__pycache__", ".pytest_cache", ".ruff_cache"}
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in skip]
        for fn in filenames:
            p = Path(dirpath) / fn
            try:
                st = p.stat()
                snap[str(p.relative_to(root))] = (st.st_size, st.st_mtime_ns)
            except OSError:
                pass
    return snap


def _copy_minimal_temp(repo_root: Path, dst: Path) -> None:
    """Copy strictly the harness and read-only upstream headers into disposable TempDir."""
    shutil.copytree(repo_root / "cpp_harness", dst / "cpp_harness")
    shutil.copytree(
        repo_root / "third_party/flatbuffers/include",
        dst / "third_party/flatbuffers/include",
    )


def run_all_isolated(repo_root: Path, write_path: Path | None, pretty: bool) -> int:
    spec_path = repo_root / "artifacts/cve_reintro_spec.json"
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    before_snap = _snapshot_tree_mtimes(repo_root)

    # 1. Clean baseline across all 10 slots inside an unpatched disposable TempDir (single compile).
    with tempfile.TemporaryDirectory(prefix="fb_cc_clean_", ignore_cleanup_errors=True) as clean_str:
        clean_repo = Path(clean_str) / "repo"
        _copy_minimal_temp(repo_root, clean_repo)
        cids = [str(case["case_id"]) for case in spec["cases"]]
        base_rc, base_out = run_cpp_harness(clean_repo, mode="cve-witness", invariant="ALL")
        clean_ok_all = base_rc == 0 and all(f"CLEAN_PASS_{cid}" in base_out for cid in cids)

    # 2. Isolated patched TempDir execution for every H1..H8 and M1..M2 case.
    case_results: list[dict[str, object]] = []
    for case in spec["cases"]:
        cid = case["case_id"]
        token = case["expected_witness_token"]
        patch_path = repo_root / case["patch"]
        actual_sha = hashlib.sha256(patch_path.read_bytes()).hexdigest()
        assert actual_sha == case["patch_sha256"], f"{cid}: patch sha256 mismatch"

        with tempfile.TemporaryDirectory(prefix=f"fb_cc_{cid}_", ignore_cleanup_errors=True) as case_str:
            case_repo = Path(case_str) / "repo"
            _copy_minimal_temp(repo_root, case_repo)
            patch_cwd = case_repo / case.get("patch_cwd", "third_party/flatbuffers")
            ap = subprocess.run(
                ["git", "apply", str(patch_path.resolve())],
                cwd=str(patch_cwd),
                capture_output=True,
                text=True,
            )
            if ap.returncode != 0:
                verdict, ok = "FAIL_PATCH_APPLY", False
                rc = int(ap.returncode)
                out_line = (ap.stderr or ap.stdout).strip()[:240]
            else:
                rc, combined = run_cpp_harness(case_repo, mode="cve-witness", invariant=cid)
                verdict, ok = classify_reintro_result(rc, combined, token)
                out_line = next((ln.strip() for ln in combined.splitlines() if token in ln), "")[:240]

            case_results.append({
                "case_id": cid,
                "advisory_id": case["advisory_id"],
                "patch": case["patch"],
                "patch_sha256": actual_sha,
                "expected_witness_token": token,
                "exit_code": rc,
                "verdict": verdict,
                "witness_line": out_line,
                "passed": ok,
            })

    after_snap = _snapshot_tree_mtimes(repo_root)
    live_repo_unchanged = before_snap == after_snap
    caught = sum(1 for r in case_results if r["verdict"] == "PASS_BUG_CAUGHT")
    all_ok = clean_ok_all and caught == len(case_results) and live_repo_unchanged

    receipt = {
        "schema_version": "flatbuffers-cve-reintro-receipt-v1",
        "repo_root": ".",
        "upstream_target": "google/flatbuffers@v26.12.11",
        "upstream_commit": spec["upstream_commit"],
        "clean_baseline_passed": clean_ok_all,
        "cases_total": len(case_results),
        "cases_caught": caught,
        "live_repo_unchanged": live_repo_unchanged,
        "passed": all_ok,
        "cases": case_results,
    }
    text = json.dumps(receipt, indent=2 if pretty else None) + "\n"
    if write_path is not None:
        write_path.write_text(text, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(text)
    return 0 if all_ok else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="FlatBuffersCodeCert isolated TempDir CVE-reintro runner")
    parser.add_argument("--repo", default=".")
    parser.add_argument("--write", default="")
    parser.add_argument("--pretty", action="store_true")
    args = parser.parse_args()
    write_path = Path(args.write) if args.write else None
    return run_all_isolated(Path(args.repo).resolve(), write_path, args.pretty)


if __name__ == "__main__":
    raise SystemExit(main())
