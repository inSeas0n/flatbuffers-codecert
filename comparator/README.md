# Palomar Comparator Bundle (`flatbuffers-codecert`)

This directory mirrors root [`comparator.json`](../comparator.json) at `comparator/flatbuffers.json` in compliance with the `palomar-comparator-v1` schema (`solution_module = "FlatBuffersCodeCert"`, `challenge_module = "Challenge"`, `lake_dir = "lean"`, `lean_toolchain = "leanprover/lean4:v4.37.0"`, `permitted_axioms = ["propext"]`).

- **Theorems Checked:** `44` headline theorems pinned in [`lean/Challenge.lean`](../lean/Challenge.lean) (`28 []`, `16 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
- **Rebuild & Parity Check:** `python3 scripts/build_comparator.py --repo .` regenerates both `comparator.json` and `comparator/flatbuffers.json` deterministically (`comparator-hash-v1`).
