# Verification Archive: `Sym_16` Four-Step Folding Prefix Lower Bound (`>= 26` AND2 Gates)

Author: Zining Li (Independent Researcher)
License: MIT (`LICENSE` for code) / CC-BY-4.0 (documentation and audit receipts)

## Scope

This archive packages the 19 pure-`Init` Lean 4.36.0 modules behind the r12 closure proof, the 26-AND2 depth-4 baseline circuit (`baseline/sym16.xag`), dual Python and C++17 circuit verifiers, the 10 sequential r12 cold-audit gate receipts (`36` cold jobs), and the 14 final archive tables.

The theorem proves that any correct acyclic circuit computing all 16 threshold functions `T_k(x) = [popcount(x) >= k]` over the basis `{AND2, XOR, 1}` that begins with four consecutive weight-preserving, dimension-dropping 1-AND folding steps between length-16 binary linear codes containing the all-ones vector requires at least 26 AND2 gates. Suffix depth and wire reuse are unrestricted.

Unprefixed multiplicative complexity remains open: `25 <= MC(Sym_16) <= 26`. Arbitrary first-four AND gates are outside the folding-prefix hypothesis.

## Re-run the Verifier

Requirements: Python 3, `g++` (C++17), and Lean 4.36.0 (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7`) with `lean` and `leanchecker` on `PATH`.

```sh
env -i PATH="<lean-4.36.0-bin>:/usr/bin:/bin" \
  OMP_NUM_THREADS=1 LEAN_NUM_THREADS=0 MIMALLOC_ARENA_RESERVE=16384 PYTHONDONTWRITEBYTECODE=1 \
  sh reproduce_all.sh
```

`verify_all.py` writes all compiled `.olean` files and C++ binaries inside a temporary directory and removes them on exit. It performs five checks:

1. **Baseline circuit**: runs `baseline/verify_circuit.py --self-test`, checks `baseline/sym16.xag` over all 65,536 inputs in both Python and freshly compiled C++17 (`OK 16 26 4 65536`), and asserts both reject a single-bit tampered output (2 controls).
2. **Lean 4.36.0 replay**: scans all 19 pure-`Init` `.lean` files for forbidden tokens and import order, compiles each with `lean -s65536 -j1 -M1000 -DwarningAsError=true`, replays each module in a separate process via `leanchecker -v`, checks exact 51/51 `#print axioms` parity against `audit_receipts/audit_fiber.json` (8 zero-axiom theorems, 43 inside `{propext, Classical.choice, Quot.sound}`), and runs 2 live negative controls (`overclaim` and `underpaid` on `Four.lean`).
3. **Cold-audit DAG and final tables**: reconciles all 10 gate JSONs (`r12_pi` through `fiber`, 36 unique cold job labels) and 14 final tables (`after.txt`, `coverage.txt`, `tickets.txt`, `route.txt`, `exits.txt`, `pending7..9.txt`, `added8..9.txt`, `conditional8.txt`, `odd8.txt`, `misses.txt`, `transfers.txt`).
4. **Receipt negative controls**: runs 5 in-memory mutations asserting `ValueError` (9/9 negative controls across circuit, Lean, and receipt checks).
5. **Bundle hygiene**: checks for email addresses, absolute user or container paths, private IP addresses, disallowed handover filenames, binaries, symlinks, cache directories, Python syntax errors, and files over 2 MiB.

## Contents

- `verify_all.py`, `reproduce_all.sh`, `LICENSE`: verifier, POSIX entrypoint, and MIT License.
- `lean/`: 19 pure-`Init` Lean 4.36.0 modules (`Descent`, `Cell`, `Repair`, `Fold`, `Six`, `Renew`, `Five`, `Pair`, `Conditional`, `Orbit`, `Projection`, `Opposite`, `Odd`, `Four`, `Rebound`, `Cap`, `Strip`, `Weave`, `Fiber`), `lean-toolchain`, and `lakefile.toml`.
- `baseline/`: `sym16.xag` (26 AND2, depth 4), `verify_circuit.py`, `check.cpp`, and `FORMAT.md`.
- `audit_receipts/`: 10 r12 cold-audit gate JSONs and 14 final archive tables.

## Verification Boundary

Lean 4.36.0 verifies the charging invariants, endpoint classification, switching lemmas, and pullback arguments. Finite column-multiset searches, low-degree support elimination, orbit enumeration, and truth-table checks ran outside Lean in dual C++ and Python cold audits summarized in `audit_receipts/`.
