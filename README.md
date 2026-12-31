# Sym_16 Four-Step Folding Prefix Lower Bound: >= 26 AND2 Gates (Full Closure of Two 12-Dim Endpoints)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/sym16-multiplicative-complexity-bound>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Full closure proving that any correct `Sym_16` circuit beginning with 4 consecutive weight-preserving, dimension-dropping 1-AND folding steps between length-16 linear codes containing the all-ones vector requires **at least 26 AND2 gates** (arbitrary suffix depth and wire reuse allowed). Both 12-dim endpoints `(8,4,0,0)` and `(10,1,1,0)` close all `698,027` 10-dim cores and `2,047` 11-dim cores each, backed by dual C++ checks, fiber certificates, and Lean 4.36.0 abstract verification.

## Honest Scope & Open Boundaries

Unprefixed multiplicative complexity remains `25 <= MC(Sym_16) <= 26`; feasibility of a general 25-AND2 circuit without the 4-step folding prefix is open.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `85` (253,321 bytes uncompressed; `7` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=46 err=0, json_checked=0 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
