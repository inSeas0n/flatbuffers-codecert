#!/usr/bin/env python3
"""Cross-platform WSL2/Linux C++17 ASan+UBSan compiler & runner for FlatBuffersCodeCert.

Compiles `cpp_harness/golden_vectors_parity.cpp` header-only against pinned
`third_party/flatbuffers/include` via `clang++ -std=c++17 -O1 -g -fsanitize=address,undefined
-fno-omit-frame-pointer -Wall -Wextra -Werror -I third_party/flatbuffers/include`
inside an ephemeral `/tmp` build directory (zero writes to repo or `third_party/`).
"""

from __future__ import annotations

import argparse
import os
import platform
import shlex
import subprocess
import sys
from pathlib import Path


def _to_wsl_path(p: Path) -> str:
    s = str(p.resolve()).replace("\\", "/")
    if len(s) >= 2 and s[1] == ":":
        return f"/mnt/{s[0].lower()}{s[2:]}"
    return s


def _run_bash(script: str, cwd: Path, timeout_sec: int = 120) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    if platform.system() == "Windows":
        wsl_cwd = _to_wsl_path(cwd)
        full_script = f"set -euo pipefail; cd {shlex.quote(wsl_cwd)}; {script}"
        cmd = ["wsl", "-d", "Ubuntu", "--", "bash", "-lc", full_script]
    else:
        full_script = f"set -euo pipefail; {script}"
        cmd = ["bash", "-lc", full_script]
    return subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, timeout=timeout_sec)


def run_cpp_harness(
    repo: Path,
    mode: str,
    invariant: str = "",
    vectors: str = "artifacts/golden_vectors.json",
    report: str = "",
    upstream_include: str = "third_party/flatbuffers/include",
) -> tuple[int, str]:
    pid = os.getpid()
    bin_path = f"/tmp/fb_codecert_oracle_{pid}_{mode}_{invariant or 'all'}"
    compile_cmd = (
        f"clang++ -std=c++17 -O1 -g -fsanitize=address,undefined "
        f"-fno-omit-frame-pointer -Wall -Wextra -Werror "
        f"-I {shlex.quote(upstream_include)} "
        f"cpp_harness/golden_vectors_parity.cpp -o {shlex.quote(bin_path)}"
    )
    run_parts = [
        'ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:halt_on_error=1"',
        'UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"',
        shlex.quote(bin_path),
        "--mode",
        shlex.quote(mode),
    ]
    if mode == "parity":
        run_parts.extend(["--vectors", shlex.quote(vectors)])
        if report:
            run_parts.extend(["--report", shlex.quote(report)])
    else:
        run_parts.extend(["--invariant", shlex.quote(invariant)])

    run_cmd = " ".join(run_parts)
    # Compile cleanly; if compile fails, tag output with COMPILE_ERROR_NOT_WITNESS (fail-closed).
    script = (
        f"trap 'cd /tmp; rm -f {shlex.quote(bin_path)}' EXIT; "
        f"if ! {compile_cmd}; then echo 'COMPILE_ERROR_NOT_WITNESS'; exit 2; fi; "
        f"{run_cmd}"
    )
    proc = _run_bash(script, repo)
    combined = (proc.stdout or "") + (proc.stderr or "")
    return int(proc.returncode), combined


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compile and execute live C++17 ASan+UBSan FlatBuffers oracle")
    parser.add_argument("--repo", default=".")
    parser.add_argument("--mode", default="parity", choices=["parity", "cve-witness"])
    parser.add_argument("--invariant", default="")
    parser.add_argument("--vectors", default="artifacts/golden_vectors.json")
    parser.add_argument("--report", default="")
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve()
    if args.mode == "cve-witness" and not args.invariant:
        sys.stderr.write("ERROR: --invariant required in cve-witness mode\n")
        return 2
    rc, out = run_cpp_harness(
        repo=repo,
        mode=args.mode,
        invariant=args.invariant,
        vectors=args.vectors,
        report=args.report,
    )
    sys.stdout.write(out)
    sys.stdout.flush()
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
