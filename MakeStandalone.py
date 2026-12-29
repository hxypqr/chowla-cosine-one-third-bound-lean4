"""Assemble the unweighted theorem from local sources using Mathlib imports only."""
from pathlib import Path

root = Path(__file__).resolve().parent
seen = set()
imports = []
parts = []


def visit(module):
    if module in seen:
        return
    seen.add(module)
    if module.startswith("Mathlib."):
        imports.append("import " + module)
        return
    if not module.startswith("Chowla."):
        raise ValueError(module)
    file = root.joinpath(*module.split(".")).with_suffix(".lean")
    body = []
    for line in file.read_text(encoding="utf-8-sig").splitlines():
        if line.startswith("import "):
            visit(line.split()[1])
        else:
            body.append(line.rstrip())
    assert body.count("noncomputable section") == 1, module
    parts.append("/-! ## " + module + " -/\n\n" + "\n".join(body).strip() + "\n\nend")


visit("Chowla.Statements")
intro = """/-!
# A cube-root bound for Chowla's cosine problem

Standalone unweighted proof based on the manuscript of Xiyu Hu.
Lean 4.32.1 and Mathlib v4.32.1. All frequencies are positive and distinct.

The explicit theorem `Chowla.chowla_one_third` and its uniform version
`Chowla.chowla_uniform` are at the end. Both use only Mathlib notation.
Generated from the modular sources by MakeStandalone.py.
-/"""
checks = """#check Chowla.chowla_one_third
#print axioms Chowla.chowla_one_third
#print axioms Chowla.chowla_uniform"""
out = "\n\n".join(["\n".join(sorted(imports)), intro, *parts, checks]) + "\n"
(root / "ChowlaOneThird.lean").write_bytes(out.encode("utf-8"))
print(f"Assembled {len(parts)} project modules in {len(out.splitlines())} lines.")
