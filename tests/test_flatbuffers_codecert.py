"""Comprehensive end-to-end verification test suite for FlatBuffersCodeCert (#93)."""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "scripts"))

from audit_live_flatbuffers import run_live_audit  # noqa: E402
from build_comparator import build_comparator  # noqa: E402
from trust_audit import (  # noqa: E402
    audit_repository,
    run_self_tests,
    strip_lean_comments_and_strings,
)

ALLOWED_PUBLIC_CODECERT_SLUGS = frozenset(
    {
        "flatbuffers-codecert",
        "llama-cpp-codecert",
        "libcrux-codecert",
        "wasmtime-codecert",
        "rustls-codecert",
        "curl-codecert",
        "openssl-codecert",
        "sqlite-codecert",
        "quiche-codecert",
        "openssh-codecert",
    }
)

# Split raw regex fragments so this test file never self-triggers zero-leak scans.
HOST_PATH_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Us" + r"ers|Anti" + r"gravity)"
    r"|App" + r"Data[/\\]Lo" + r"cal[/\\]Te" + r"mp)"
)
CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def test_constellation_core_v170_pin() -> None:
    pin = json.loads((REPO / "artifacts/constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor = REPO / pin["vendored_path"]
    assert vendor.is_file()
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]
    assert pin["version"] == "1.7.0"
    assert pin["excluded_from_tier1_denominator"] is True
    assert len(pin["pillars_consumed"]) == 7


def test_upstream_flatbuffers_pin_if_checked_out() -> None:
    pin = json.loads((REPO / "artifacts/upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["tag"] == "v26.12.11"
    assert pin["commit"] == "2dd7856f43061de02fae4f41470149fe108dd1b8"
    assert pin["license"] == "Apache-2.0"
    assert pin["lf_canonical"] is True
    assert len(pin["file_sha256"]) == 31
    if (REPO / pin["checkout_path"]).is_dir():
        rep = run_live_audit(REPO)
        assert rep["pin_verified"] is True
        assert rep["commit_matches"] is True
        assert rep["auto_embargo_latched"] is False
        assert rep["embargo_status"] == "CLEAR_PUBLIC_PATCHED_UPSTREAM"


def test_verify_axioms_and_challenge_zero_choice() -> None:
    va = (REPO / "lean/VerifyAxioms.lean").read_text(encoding="utf-8")
    ch = (REPO / "lean/Challenge.lean").read_text(encoding="utf-8")

    va_infos = re.findall(r"^/-- info: (.*?) -/$", va, re.M)
    ch_infos = re.findall(r"^/-- info: (.*?) -/$", ch, re.M)
    ch_examples = re.findall(r"^example\b", ch, re.M)

    assert len(va_infos) == 102
    assert len(ch_infos) == 44
    assert len(ch_examples) == 25

    va_zero = sum(1 for ln in va_infos if "does not depend on any axioms" in ln)
    va_propext = sum(1 for ln in va_infos if "depends on axioms: [propext]" in ln)
    assert va_zero == 82
    assert va_propext == 20
    assert va_zero + va_propext == len(va_infos)

    ch_zero = sum(1 for ln in ch_infos if "does not depend on any axioms" in ln)
    ch_propext = sum(1 for ln in ch_infos if "depends on axioms: [propext]" in ln)
    assert ch_zero == 28
    assert ch_propext == 16
    assert ch_zero + ch_propext == len(ch_infos)

    for info in va_infos + ch_infos:
        assert "Classical.choice" not in info
        assert "Quot.sound" not in info
        assert "sorryAx" not in info
        assert "Lean.ofReduceBool" not in info

    # Verify comment-stripped project-owned public theorem count matches VerifyAxioms.lean
    public_thms = 0
    for lf in sorted((REPO / "lean/FlatBuffersCodeCert").rglob("*.lean")):
        stripped = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"), mask_strings=True)
        public_thms += len(re.findall(r"(?m)^theorem\s+[A-Za-z0-9_']+", stripped))
    assert public_thms == len(va_infos) == 102


def test_lowercase_neg_controls_case_sensitive() -> None:
    neg_dir = REPO / "lean/neg"
    assert neg_dir.is_dir()
    # NTFS case-sensitive absence check for uppercase `Neg*.lean`
    uppercase_bad = [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")]
    assert uppercase_bad == []
    neg_files = sorted(p for p in neg_dir.glob("*.lean") if p.name.startswith("neg_"))
    assert len(neg_files) == 8
    for nf in neg_files:
        txt = nf.read_text(encoding="utf-8")
        assert "FlatBuffersCodeCert." in txt
        assert "decide" in txt


def test_comparator_parity_and_hash() -> None:
    fresh = build_comparator(REPO)
    root_doc = json.loads((REPO / "comparator.json").read_text(encoding="utf-8"))
    mirror_doc = json.loads((REPO / "comparator/flatbuffers.json").read_text(encoding="utf-8"))
    assert root_doc == mirror_doc == fresh
    assert root_doc["solution_module"] == "FlatBuffersCodeCert"
    assert root_doc["lake_dir"] == "lean"
    assert root_doc["permitted_axioms"] == ["propext"]
    assert len(root_doc["theorem_names"]) == 44


def test_dual_tcb_and_zero_loc_delta_vs_rc() -> None:
    tb = audit_repository(REPO)
    st = run_self_tests()
    assert st["passed"] is True
    assert st["passed_count"] == 14
    assert tb["passed"] is True
    assert tb["anti_goodhart_vendor_excluded"] is True
    assert tb["tier1_ratio_pct"] <= 5.0
    assert tb["tier1_transitive_pct"] <= 5.0
    assert tb["ffi_extern_c_count"] == 0
    assert tb["lean_forbidden_hits"] == []
    assert tb["cpp_extern_c_hits"] == []
    assert tb["py_forbidden_hits"] == []

    # Disk receipt parity
    disk_tb = json.loads((REPO / "artifacts/trust_boundary_report.json").read_text(encoding="utf-8"))
    assert disk_tb["tier1_spec_loc"] == tb["tier1_spec_loc"]
    assert disk_tb["project_owned_loc"] == tb["project_owned_loc"]
    assert disk_tb["full_repo_loc"] == tb["full_repo_loc"]
    assert disk_tb["tier1_transitive_loc"] == tb["tier1_transitive_loc"]

    # Zero-LOC delta vs rc trust-audit boundary (when rc CLI is installed)
    rc_exe = shutil.which("rc")
    if rc_exe:
        rc_out = json.loads(
            subprocess.check_output(
                [rc_exe, "trust-audit", "boundary", str(REPO), "--exclude-dir", "third_party", "--exclude-dir", "neg"],
                text=True,
            )
        )
        assert rc_out["passed"] is True
        assert rc_out["sorry_count"] == 0
        assert rc_out["boundary_loc"] == 0
        assert rc_out["total_loc"] == tb["full_repo_loc"]
        assert rc_out["safe_host_loc"] == tb["safe_host_loc"]
        assert rc_out["machine_verified_loc"] == (
            tb["tier1_spec_loc"] + tb["verified_lean_loc"] + tb["vendored_canon_loc"]
        )


def test_golden_vectors_and_live_parity_locked() -> None:
    gv_path = REPO / "artifacts/golden_vectors.json"
    gv_raw = gv_path.read_bytes()
    assert b"\r\n" not in gv_raw
    sha_line = (REPO / "artifacts/golden_vectors.json.sha256").read_text(encoding="utf-8").strip()
    assert sha_line.startswith(hashlib.sha256(gv_raw).hexdigest() + "  ")

    gv = json.loads(gv_raw.decode("utf-8"))
    assert gv["total_vectors"] == 200
    assert gv["accept_vectors"] == 100
    assert gv["reject_vectors"] == 100
    assert len(gv["vectors"]) == 200

    per_inv: dict[str, list[bool]] = {}
    for row in gv["vectors"]:
        per_inv.setdefault(row["invariant"], []).append(bool(row["expected_accept"]))
    assert sorted(per_inv.keys()) == ["H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8", "M1", "M2"]
    for inv, vals in per_inv.items():
        assert len(vals) == 20, f"{inv} must have 20 vectors"
        assert sum(vals) == 10, f"{inv} must have 10 accept vectors"

    pr = json.loads((REPO / "artifacts/parity_report.json").read_text(encoding="utf-8"))
    assert pr["passed"] is True
    assert pr["total_vectors"] == 200
    assert pr["checked_vectors"] == 200
    assert pr["matches"] == 200
    assert pr["mismatches"] == 0
    assert pr["agreement_rate"] == 1.0
    assert pr["pearson_r"] == 1.0
    assert pr["max_abs_drift"] == 0.0
    assert pr["verdict"] == "PASS_EXACT_PARITY"
    assert pr["embargo_status"] == "CLEAR_PUBLIC_PATCHED_UPSTREAM"

    # Cross-doc vector-count lock
    for doc_rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO / doc_rel).read_text(encoding="utf-8")
        assert "200" in txt, f"total_vectors 200 missing in {doc_rel}"


def test_cve_reintro_patches_and_receipts() -> None:
    spec = json.loads((REPO / "artifacts/cve_reintro_spec.json").read_text(encoding="utf-8"))
    rep = json.loads((REPO / "artifacts/cve_reintro_report.json").read_text(encoding="utf-8"))
    assert rep["passed"] is True
    assert rep["clean_baseline_passed"] is True
    assert rep["live_repo_unchanged"] is True
    assert rep["cases_total"] == 10
    assert rep["cases_caught"] == 10

    fb_dir = REPO / "third_party/flatbuffers"
    for case, res in zip(spec["cases"], rep["cases"], strict=True):
        cid = case["case_id"]
        assert res["case_id"] == cid
        assert res["verdict"] == "PASS_BUG_CAUGHT"
        assert res["passed"] is True
        assert res["expected_witness_token"] == case["expected_witness_token"]
        patch_p = REPO / case["patch"]
        assert patch_p.is_file()
        assert _lf_sha256(patch_p) == case["patch_sha256"] == res["patch_sha256"]

        cat = case["category"]
        wjson = json.loads(
            (REPO / "lean/FlatBuffersCodeCert/BugInjection" / cat / cid / "witness.json").read_text(encoding="utf-8")
        )
        assert wjson["patch_sha256"] == case["patch_sha256"]
        assert wjson["expected_witness_token"] == case["expected_witness_token"]

        if fb_dir.is_dir():
            chk = subprocess.run(
                ["git", "apply", "--check", str(patch_p.resolve())],
                cwd=str(fb_dir),
                capture_output=True,
                text=True,
            )
            assert chk.returncode == 0, f"git apply --check failed for {cid}: {chk.stderr}"


def test_hf_export_and_disjoint_harbor_seeds() -> None:
    hf = json.loads((REPO / "artifacts/hf_bug_injection_export.json").read_text(encoding="utf-8"))
    seeds = json.loads((REPO / "artifacts/codecert_bench_seeds.json").read_text(encoding="utf-8"))

    assert hf["schema_version"] == "hf-bug-injection-export-v1.4"
    assert hf["language"] == "cpp"
    assert hf["domain"] == "cpp_zero_copy_binary_verifier"
    assert hf["auto_embargo_latched"] is False
    assert hf["total_rows"] == 10
    assert len(hf["rows"]) == 10
    row_keys = set(hf["rows"][0].keys())
    for row in hf["rows"]:
        assert set(row.keys()) == row_keys
        assert row["language"] == "cpp"
        assert row["domain"] == "cpp_zero_copy_binary_verifier"
        assert row["cve_reintro_status"] == "PASS_BUG_CAUGHT"
        assert _lf_sha256(REPO / row["patch"]) == row["patch_sha256"]

    assert seeds["schema_version"] == "codecert-bench-seeds-v1.3"
    assert seeds["holdout_only"] is True
    assert seeds["hf_export_overlap_count"] == 0
    assert len(seeds["seeds"]) == 4
    hf_advs = {str(r["advisory_id"]).upper() for r in hf["rows"] if r.get("advisory_id")}
    for s in seeds["seeds"]:
        assert s["seed_id"].startswith("seed-r")
        assert isinstance(s["description"], str) and len(s["description"].strip()) >= 20
        assert (s.get("advisory_id") or "").upper() not in hf_advs


def test_docs_report_theorem_names_and_metadata_budgets() -> None:
    va = (REPO / "lean/VerifyAxioms.lean").read_text(encoding="utf-8")
    va_thms = set(re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", va, re.M))
    spec_txt = (REPO / "lean/FlatBuffersCodeCert/Spec/SecuritySpec.lean").read_text(encoding="utf-8")
    spec_defs = {f"FlatBuffersCodeCert.Spec.SecuritySpec.{m}" for m in re.findall(r"^def\s+([A-Za-z0-9_']+)", spec_txt, re.M)}

    report_txt = (REPO / "docs/REPORT.md").read_text(encoding="utf-8")
    cited = set(re.findall(r"`(FlatBuffersCodeCert\.[A-Za-z0-9_.']+)`", report_txt))
    assert len(cited) >= 15
    for sym in sorted(cited):
        leaf = sym.rsplit(".", 1)[-1]
        if leaf in ("lean", "All"):
            continue
        if sym in spec_defs:
            continue
        if sym.startswith(("FlatBuffersCodeCert.Proofs.", "FlatBuffersCodeCert.BugInjection.", "FlatBuffersCodeCert.Spec.VectorSchema.")):
            # Allow module names (`FlatBuffersCodeCert.Proofs.Compositional`) vs theorem names
            if leaf[0].isupper():
                continue
            assert sym in va_thms, f"Stale theorem name in docs/REPORT.md: {sym}"

    # UX byte budgets & metadata presence
    llms_bytes = (REPO / "llms.txt").read_bytes()
    agents_bytes = (REPO / "AGENTS.md").read_bytes()
    assert len(llms_bytes) <= 2560
    assert len(agents_bytes) <= 2048
    for req in (
        "README.md",
        "CITATION.cff",
        "codemeta.json",
        ".zenodo.json",
        "formalization.yaml",
        "SECURITY.md",
        "docs/REPORT.md",
        "docs/TRUSTED_BASE.md",
        "assets/hero-light.svg",
        "assets/hero-dark.svg",
    ):
        assert (REPO / req).is_file(), f"Missing required file: {req}"


def test_lf_hygiene_and_zero_path_or_embargo_leaks() -> None:
    vr_path = REPO / "artifacts/verify_all_report.json"
    if vr_path.is_file():
        vr = json.loads(vr_path.read_text(encoding="utf-8"))
        assert "elapsed_sec" not in vr
        assert vr["passed"] is True

    text_exts = {
        ".lean", ".cpp", ".h", ".py", ".json", ".toml", ".yaml", ".yml",
        ".md", ".diff", ".svg", ".txt", ".cff", ".gitattributes", ".gitignore",
    }
    skip = {".git", ".lake", "third_party", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for path in sorted(REPO.rglob("*")):
        if not path.is_file():
            continue
        if any(p in skip for p in path.relative_to(REPO).parts):
            continue
        if path.suffix not in text_exts and path.name not in (
            "LICENSE", "LICENSE-DATA-CC0", "LICENSE-DOCS-CC-BY-4.0", ".gitattributes", ".gitignore"
        ):
            continue
        raw = path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {path}"
        assert b"\r\n" not in raw, f"CRLF found in {path}"
        txt = raw.decode("utf-8")
        assert HOST_PATH_LEAK_RE.search(txt) is None, f"Host path leak in {path}"
        for slug in CODECERT_SLUG_RE.findall(txt):
            assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, f"Unallowlisted slug '{slug}' in {path}"
