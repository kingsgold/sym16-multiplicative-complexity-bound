#!/usr/bin/env python3
"""Self-contained verifier for the Sym_16 four-step folding lower-bound package.

Checks:
  A. Baseline 26-AND2 depth-4 witness (sym16.xag) via Python and C++17 over all 65,536
     inputs, plus 2 destructive circuit negative controls.
  B. 19 pure-Init Lean 4.36.0 modules compiled with -DwarningAsError=true, replayed per
     module via leanchecker -v, 51/51 #print axioms parity against audit_fiber.json,
     plus 2 live destructive Lean negative controls (overclaim and underpaid).
  C. All 10 sequential r12 cold-audit gate receipts (36 cold jobs) and 14 final archive
     tables (endpoints, layers 7-9, 14 parallel 9D cosets, 64 tickets, 7,436 routes,
     0 remaining exits).
  D. 5 destructive JSON/table negative controls asserting ValueError (total 9/9).
  E. Generic hygiene scan across every packaged file (no emails, no local/container
     absolute paths, no private IPv4 addresses, no disallowed handover filenames,
     no binaries, no symlinks, no caches, every file <= 2 MiB, Python AST parseable).
"""

from __future__ import annotations

import ast
import copy
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import Any

LEAN_MODULES = [
    "Descent",
    "Cell",
    "Repair",
    "Fold",
    "Six",
    "Renew",
    "Five",
    "Pair",
    "Conditional",
    "Orbit",
    "Projection",
    "Opposite",
    "Odd",
    "Four",
    "Rebound",
    "Cap",
    "Strip",
    "Weave",
    "Fiber",
]
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_LEAN_COMMIT = "611c117bfaf7"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_EMPTY_AXIOMS = {
    "fiber_free",
    "five_steps",
    "four_steps",
    "pull_barrier",
    "six_steps",
    "subface_cost",
    "switch_cell",
    "weave_values",
}
SHORTCUT_RE = re.compile(
    r"\b(sorry|sorryAx|admit|unsafe|axiom|native_decide|extern|partial|implemented_by)\b"
)
IMPORT_RE = re.compile(r"^import\s+(\S+)\s*$", re.M)
AXIOM_DEP_RE = re.compile(r"^'Descent\.([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)
AXIOM_NONE_RE = re.compile(r"^'Descent\.([^']+)' does not depend on any axioms$", re.M)

GATE_ORDER = [
    "r12_pi",
    "sides",
    "strong",
    "ten",
    "cap",
    "strip",
    "parallel",
    "patch",
    "weave",
    "fiber",
]
GATE_PARENTS = {
    "strong": "sides",
    "ten": "sides",
    "cap": "strong",
    "strip": "cap",
    "parallel": "cap",
    "patch": "parallel",
    "weave": "patch",
    "fiber": "weave",
}

EXPECTED_COVERAGE = [[15435, 9285, 931, 1084289], [0, 0, 0, 0]]
EXPECTED_SHAPES = [[8, 4, 0, 0], [10, 1, 1, 0]]
EXPECTED_PRIOR_RUN = "lead_audit/check_20261229T185908.859743Z"

ALLOWED_EXTENSIONS = {".lean", ".toml", ".py", ".cpp", ".md", ".xag", ".json", ".txt", ".sh", ""}
ALLOWED_BARE_NAMES = {"LICENSE", "lean-toolchain"}
MAX_FILE_BYTES = 2 * 1024 * 1024
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
ABS_PATH_RE = re.compile(r"(?:/h[o]me/|/U[s]ers/|/t[m]p/|/private/t[m]p/|/con[t]ent/|[f]ile:///|[A-Za-z]:\\U[s]ers\\)")
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}|127\.\d{1,3}\.\d{1,3}\.\d{1,3}"
    r"|192\.168\.\d{1,3}\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}"
    r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3})\b"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def parse_rows(text: str) -> list[list[int]]:
    rows: list[list[int]] = []
    for line in text.splitlines():
        s = line.strip()
        if s:
            rows.append([int(x) for x in s.split()])
    return rows


def check_baseline(root: Path, tmp: Path) -> int:
    bdir = root / "baseline"
    xag = bdir / "sym16.xag"
    py_ver = bdir / "verify_circuit.py"
    cpp_src = bdir / "check.cpp"
    require(xag.is_file() and py_ver.is_file() and cpp_src.is_file(), "missing baseline files")

    st = subprocess.run([sys.executable, str(py_ver), "--self-test"], capture_output=True, text=True)
    require(st.returncode == 0 and st.stdout.strip() == "OK self-test", f"python self-test failed: {st.stdout}{st.stderr}")

    py_ok = subprocess.run([sys.executable, str(py_ver), "16", str(xag)], capture_output=True, text=True)
    require(py_ok.returncode == 0 and py_ok.stdout.strip() == "OK 16 26 4 65536",
            f"python sym16 failed: {py_ok.stdout}{py_ok.stderr}")

    cpp_bin = tmp / "check_sym16"
    bld = subprocess.run(
        ["g++", "-O2", "-std=c++17", str(cpp_src), "-o", str(cpp_bin)],
        capture_output=True, text=True,
    )
    require(bld.returncode == 0, f"g++ compile failed: {bld.stderr}")

    cpp_ok = subprocess.run([str(cpp_bin), "16", str(xag)], capture_output=True, text=True)
    require(cpp_ok.returncode == 0 and cpp_ok.stdout.strip() == "OK 16 26 4 65536",
            f"cpp sym16 failed: {cpp_ok.stdout}{cpp_ok.stderr}")

    # 2 destructive circuit controls: flip one output line mask
    raw_lines = xag.read_text(encoding="utf-8").splitlines(keepends=True)
    mut_idx = next(i for i, ln in enumerate(raw_lines) if ln.startswith("= "))
    bad_val = int(raw_lines[mut_idx].split()[1]) ^ 1
    raw_lines[mut_idx] = f"= {bad_val}\n"
    bad_xag = tmp / "bad_sym16.xag"
    bad_xag.write_text("".join(raw_lines), encoding="utf-8")

    py_bad = subprocess.run([sys.executable, str(py_ver), "16", str(bad_xag)], capture_output=True, text=True)
    require(py_bad.returncode != 0 and "REJECT" in (py_bad.stdout + py_bad.stderr),
            "python verifier accepted tampered sym16.xag")
    cpp_bad = subprocess.run([str(cpp_bin), "16", str(bad_xag)], capture_output=True, text=True)
    require(cpp_bad.returncode != 0 and "REJECT" in (cpp_bad.stdout + cpp_bad.stderr),
            "cpp verifier accepted tampered sym16.xag")
    return 2


def check_lean(root: Path, tmp: Path, expected_axioms: dict[str, list[str]]) -> tuple[int, int]:
    ldir = root / "lean"
    tc = (ldir / "lean-toolchain").read_text(encoding="utf-8").strip()
    require(tc == f"leanprover/lean4:v{EXPECTED_LEAN_VERSION}", f"toolchain mismatch: {tc}")

    for idx, mod in enumerate(LEAN_MODULES):
        p = ldir / f"{mod}.lean"
        require(p.is_file(), f"missing Lean module: {mod}.lean")
        src = p.read_text(encoding="utf-8")
        require(not SHORTCUT_RE.search(src), f"forbidden Lean token in {mod}.lean")
        imports = IMPORT_RE.findall(src)
        allowed_imps = {"Init", *LEAN_MODULES[:idx]}
        require(imports and all(imp in allowed_imps for imp in imports),
                f"disallowed imports in {mod}.lean: {imports}")

    ver = subprocess.run(["lean", "--version"], capture_output=True, text=True)
    require(ver.returncode == 0, f"lean --version failed: {ver.stderr}")
    ver_line = ver.stdout.strip()
    require(ver_line.startswith(f"Lean (version {EXPECTED_LEAN_VERSION},"), f"unexpected Lean version: {ver_line}")
    require(EXPECTED_LEAN_COMMIT in ver_line, f"unexpected Lean commit: {ver_line}")

    libdir_proc = subprocess.run(["lean", "--print-libdir"], capture_output=True, text=True)
    require(libdir_proc.returncode == 0, f"lean --print-libdir failed: {libdir_proc.stderr}")
    stdlib_dir = libdir_proc.stdout.strip()

    olean_dir = tmp / "oleans"
    olean_dir.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = f"{olean_dir}:{stdlib_dir}"
    env["LEAN_NUM_THREADS"] = "0"
    env["MIMALLOC_ARENA_RESERVE"] = "16384"

    all_out: list[str] = []
    for mod in LEAN_MODULES:
        cmd = [
            "lean", "-s65536", "-j1", "-M1000", "-DwarningAsError=true",
            "-o", str(olean_dir / f"{mod}.olean"),
            str(ldir / f"{mod}.lean"),
        ]
        res = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=300)
        combined = res.stdout + res.stderr
        require(res.returncode == 0, f"lean compile failed on {mod}: {combined}")
        require("warning:" not in combined and "error:" not in combined and "sorryAx" not in combined,
                f"unexpected diagnostic in {mod}: {combined}")
        all_out.append(combined)

    for mod in LEAN_MODULES:
        res = subprocess.run(["leanchecker", "-v", mod], env=env, capture_output=True, text=True, timeout=300)
        combined = res.stdout + res.stderr
        require(res.returncode == 0, f"leanchecker failed on {mod}: rc={res.returncode} {combined}")
        require("error:" not in combined and "sorryAx" not in combined,
                f"leanchecker diagnostic in {mod}: {combined}")

    joined = "\n".join(all_out)
    parsed_axioms: dict[str, list[str]] = {}
    for m in AXIOM_NONE_RE.finditer(joined):
        parsed_axioms[m.group(1)] = []
    for m in AXIOM_DEP_RE.finditer(joined):
        used = [x.strip() for x in m.group(2).split(",") if x.strip()]
        parsed_axioms[m.group(1)] = used

    require(len(parsed_axioms) >= 51, f"expected >= 51 #print axioms lines, got {len(parsed_axioms)}")
    require(set(expected_axioms.keys()) <= set(parsed_axioms.keys()),
            f"missing audited #print axioms: {sorted(set(expected_axioms) - set(parsed_axioms))}")
    for name, used in parsed_axioms.items():
        require(set(used) <= PERMITTED_AXIOMS, f"forbidden axiom in {name}: {used}")
    audited_slice = {name: parsed_axioms[name] for name in expected_axioms}
    require(audited_slice == expected_axioms, "live Lean axioms disagree with audit_fiber.json")
    empty_now = {name for name, used in audited_slice.items() if not used}
    require(empty_now == EXPECTED_EMPTY_AXIOMS, f"empty-axiom theorem set mismatch: {sorted(empty_now)}")

    # 2 live destructive Lean negative controls on Four.lean
    four_src = (ldir / "Four.lean").read_text(encoding="utf-8")
    overclaim = four_src.replace("26 ≤ n :=", "27 ≤ n :=", 1)
    require(overclaim != four_src, "overclaim mutation did not apply")
    oc = subprocess.run(
        ["lean", "-s65536", "-j1", "-M1000", "--stdin"],
        input=overclaim, env=env, capture_output=True, text=True, timeout=300,
    )
    oc_out = oc.stdout + oc.stderr
    require(oc.returncode == 1 and "error:" in oc_out and "27 ≤ n" in oc_out and "26 ≤ n" in oc_out,
            f"overclaim negative control failed: rc={oc.returncode} {oc_out[:300]}")

    underpaid = four_src.replace("(endpt : Receipt F targets Z.cheap 7)", "(endpt : Receipt F targets Z.cheap 6)", 1)
    require(underpaid != four_src, "underpaid mutation did not apply")
    up = subprocess.run(
        ["lean", "-s65536", "-j1", "-M1000", "--stdin"],
        input=underpaid, env=env, capture_output=True, text=True, timeout=300,
    )
    up_out = up.stdout + up.stderr
    require(up.returncode == 1 and "error:" in up_out and "6 ≤" in up_out and "7 ≤" in up_out,
            f"underpaid negative control failed: rc={up.returncode} {up_out[:300]}")

    return 51, 2


def load_receipts(root: Path) -> tuple[dict[str, dict[str, Any]], dict[str, str]]:
    adir = root / "audit_receipts"
    gates: dict[str, dict[str, Any]] = {}
    for k in GATE_ORDER:
        p = adir / f"audit_{k}.json"
        require(p.is_file(), f"missing gate JSON: audit_{k}.json")
        gates[k] = json.loads(p.read_text(encoding="utf-8"))
    table_names = [
        "after.txt", "coverage.txt", "tickets.txt", "route.txt", "exits.txt",
        "pending7.txt", "pending8.txt", "pending9.txt", "added8.txt", "added9.txt",
        "conditional8.txt", "odd8.txt", "misses.txt", "transfers.txt",
    ]
    tables: dict[str, str] = {}
    for fn in table_names:
        p = adir / fn
        require(p.is_file(), f"missing table: {fn}")
        tables[fn] = p.read_text(encoding="utf-8")
    return gates, tables


def _keyed(rows: list[list[int]], offset: int, label: str) -> dict[int, list[int]]:
    out: dict[int, list[int]] = {}
    for r in rows:
        k = r[offset]
        require(k not in out, f"duplicate key {k} in {label}")
        out[k] = r
    return out


def verify_receipts(gates: dict[str, dict[str, Any]], tables: dict[str, str]) -> dict[str, int]:
    seen_runs: set[str] = set()
    all_jobs: set[str] = set()
    for k in GATE_ORDER:
        g = gates[k]
        require(g.get("all_passed") is True, f"{k}: all_passed != True")
        require(g.get("cold_reproduced") is True, f"{k}: cold_reproduced != True")
        require(g.get("independent_cpp") is True, f"{k}: independent_cpp != True")
        require(g.get("auto_submit") is False, f"{k}: auto_submit != False")
        require(g.get("resources") == {"cpu": 0, "cloud": 0, "gpu": 0}, f"{k}: resources non-zero")
        require(g.get("protected") == 4328, f"{k}: protected != 4328")
        require(g.get("prior") == EXPECTED_PRIOR_RUN, f"{k}: prior run mismatch")
        require(g.get("sym16") == {"lower": 25, "upper": 26, "at_most_25": "UNKNOWN"}, f"{k}: sym16 scope mismatch")
        require(g.get("five_step_lower") == 26, f"{k}: five_step_lower != 26")
        run = g.get("run")
        require(isinstance(run, str) and run not in seen_runs, f"{k}: duplicate/missing run id")
        seen_runs.add(run)

        if k in GATE_PARENTS:
            require(g.get("parent") == gates[GATE_PARENTS[k]]["run"], f"{k}: parent DAG mismatch")
        if "first_endpoint" in g:
            require(g["first_endpoint"] == gates["ten"]["run"], f"{k}: first_endpoint link mismatch")
        if "strip" in g:
            require(g["strip"] == gates["strip"]["run"], f"{k}: strip link mismatch")

        lean = g.get("lean", {})
        require(lean.get("version") == EXPECTED_LEAN_VERSION, f"{k}: lean version mismatch")
        require(lean.get("overclaim") == "REJECT" and lean.get("underpaid") == "REJECT", f"{k}: lean controls != REJECT")

        for pair in [g["jobs"], *g.get("local_jobs", [])]:
            require(len(pair) == 2 and pair[0] != pair[1], f"{k}: invalid cold job pair")
            all_jobs.update(pair)

        eps = g.get("endpoints", [])
        require(len(eps) == 2, f"{k}: expected 2 endpoints")
        for e, shape in zip(eps, EXPECTED_SHAPES):
            require(e["shape"] == shape, f"{k}: endpoint shape mismatch")
            require((e["triples"], e["pairs"], e["singles"]) == (50955971, 698027, 2047), f"{k}: core counts mismatch")

    require(len(all_jobs) == 36, f"expected 36 unique cold jobs, got {len(all_jobs)}")

    fin = gates["fiber"]
    require(fin["lean"]["modules"] == LEAN_MODULES, "fiber lean modules mismatch")
    require(len(fin["lean"]["axioms"]) == 51, "fiber axioms count != 51")
    for name, used in fin["lean"]["axioms"].items():
        require(set(used) <= PERMITTED_AXIOMS, f"fiber forbidden axiom in {name}")

    require(fin.get("four_step_covered") is True, "four_step_covered != True")
    for e in fin["endpoints"]:
        require(e.get("demand7") is True and e.get("lower") == 26, "endpoint missing demand7/lower=26")
        require(e.get("open_pairs") == 0 and e.get("open_singles") == 0 and e.get("open_bottoms") == 0,
                "endpoint has open upper flags")
    require(fin["endpoints"][1].get("open_flags") == 0, "second endpoint open_flags != 0")

    # after.txt matches direct counts
    after_rows = parse_rows(tables["after.txt"])
    it = iter(after_rows)
    for d_ep in fin["direct"]:
        hdr = next(it)
        children = [next(it) for _ in range(hdr[3])]
        require(hdr[:3] == d_ep["shape"][:3], "after.txt shape mismatch")
        require([c[0] for c in children] == d_ep["open_ids"], "after.txt open_ids mismatch")
        require(sum(c[4] for c in children) == hdr[4] == d_ep["open_triples"], "after.txt triple mass mismatch")
        require(hdr[5:] == [d_ep["open_pairs"], d_ep["open_singles"], d_ep["open_bottoms"]], "after.txt open counts mismatch")
    require(next(it, None) is None, "after.txt trailing rows")

    # coverage.txt
    cov = parse_rows(tables["coverage.txt"])
    require(cov == fin["coverage"] == EXPECTED_COVERAGE, f"coverage.txt mismatch: {cov}")

    # cosets
    cosets = fin["cosets"]
    require(len(cosets) == 14, f"expected 14 cosets, got {len(cosets)}")
    require(sum(1 for c in cosets if c[3] == 0) == 8, "expected 8 closed cosets")
    require(sum(c[3] for c in cosets) == 1507, "open coset first-plane sum != 1507")
    require(fin["open_cosets"] == [], "open_cosets non-empty")

    # tickets.txt, route.txt, exits.txt
    tk_rows = parse_rows(tables["tickets.txt"])
    require(len(tk_rows) == 64, f"tickets.txt expected 64 rows, got {len(tk_rows)}")
    tickets = _keyed(tk_rows, 0, "tickets.txt")
    paid_count = sum(1 for r in tk_rows if r[4] == 1)
    wit_count = sum(1 for r in tk_rows if r[4] == 2)
    require(paid_count == 50 and wit_count == 14, f"ticket classes mismatch: paid={paid_count}, wit={wit_count}")
    require(fin["stats"]["paid"] == 50 and fin["stats"]["witness"] == 14, "stats ticket counts mismatch")

    routes = parse_rows(tables["route.txt"])
    require(len(routes) == 7436 == fin["stats"]["assigned"], f"route.txt length mismatch: {len(routes)}")
    used_tids: set[int] = set()
    for j, r in enumerate(routes, 1):
        require(r[0] == j and len(r) == 11 and r[1] != 0, f"bad route row {j}")
        require(r[1] in tickets and tickets[r[1]][4] in (1, 3), f"route {j} cites ineligible ticket {r[1]}")
        used_tids.add(r[1])
    require(len(used_tids) == 50, f"expected 50 unique used paid tickets, got {len(used_tids)}")

    exits = parse_rows(tables["exits.txt"])
    require(exits == [] and fin["stats"]["remaining"] == 0, "exits.txt non-empty")

    # layers 7, 8, 9
    p7 = parse_rows(tables["pending7.txt"])
    p8 = _keyed(parse_rows(tables["pending8.txt"]), 1, "pending8.txt")
    p9 = _keyed(parse_rows(tables["pending9.txt"]), 1, "pending9.txt")
    require(len(p7) == 108 and sum(r[1] for r in p7) == 98, "pending7 mismatch")
    require(len(p8) == 91 and sum(r[2] for r in p8.values()) == 81, "pending8 mismatch")
    require(len(p9) == 31 and sum(r[2] for r in p9.values()) == 7, "pending9 mismatch")

    a8 = _keyed(parse_rows(tables["added8.txt"]), 1, "added8.txt")
    a9 = _keyed(parse_rows(tables["added9.txt"]), 1, "added9.txt")
    require(sorted(a8) == fin["layer8"]["added"] == [92526], "added8 mismatch")
    require(len(a9) == 124 and sorted(a9) == fin["layer9"]["added"], "added9 mismatch")
    require(not (a8.keys() & p8.keys()) and not (a9.keys() & p9.keys()), "added/pending overlap")

    c8 = _keyed(parse_rows(tables["conditional8.txt"]), 1, "conditional8.txt")
    o8 = _keyed(parse_rows(tables["odd8.txt"]), 1, "odd8.txt")
    require(len(c8) == 36 == fin["conditional8"]["total"], "conditional8 count mismatch")
    require(len(o8) == 26 and sorted(o8) == fin["odd8"], "odd8 mismatch")
    require(not (c8.keys() & o8.keys()), "conditional8/odd8 overlap")
    require(all(p8.get(k) == v for k, v in (c8 | o8).items()), "conditional8/odd8 not subset of pending8")

    misses = parse_rows(tables["misses.txt"])
    require(len(misses) == 31, "misses.txt count != 31")
    tags = Counter("hot" if h else "cap" if c else "support" if why == 1 else "paired"
                   for i, h, c, why, *t in misses)
    require(dict(tags) == {"paired": 21, "hot": 7, "support": 3}, f"misses tags mismatch: {dict(tags)}")

    return {
        "gates": len(GATE_ORDER),
        "jobs": len(all_jobs),
        "routes": len(routes),
        "used_tickets": len(used_tids),
    }


def run_receipt_negative_controls(gates: dict[str, dict[str, Any]], tables: dict[str, str]) -> int:
    def expect_reject(name: str, mutate) -> None:
        g2 = copy.deepcopy(gates)
        t2 = copy.deepcopy(tables)
        mutate(g2, t2)
        try:
            verify_receipts(g2, t2)
        except ValueError:
            return
        raise AssertionError(f"negative control FAILED to reject: {name}")

    # 1. Inject sorryAx into audit_fiber lean axioms
    expect_reject(
        "Inject sorryAx into all_four axioms",
        lambda g, t: g["fiber"]["lean"]["axioms"]["all_four"].append("sorryAx"),
    )
    # 2. Corrupt coverage.txt second row
    expect_reject(
        "Corrupt coverage.txt residual row",
        lambda g, t: t.__setitem__("coverage.txt", t["coverage.txt"].replace("0 0 0 0", "1 0 0 0")),
    )
    # 3. Set first route.txt ticket id to 0
    expect_reject(
        "Zero out route.txt ticket id",
        lambda g, t: t.__setitem__(
            "route.txt",
            "\n".join(
                ["1 0 " + " ".join(t["route.txt"].splitlines()[0].split()[2:])]
                + t["route.txt"].splitlines()[1:]
            ) + "\n",
        ),
    )
    # 4. Drop one row from added9.txt
    expect_reject(
        "Drop one row from added9.txt",
        lambda g, t: t.__setitem__("added9.txt", "\n".join(t["added9.txt"].splitlines()[:-1]) + "\n"),
    )
    # 5. Flip first endpoint demand7 to False
    expect_reject(
        "Flip endpoint[0] demand7 to False",
        lambda g, t: g["fiber"]["endpoints"][0].__setitem__("demand7", False),
    )
    return 5


def verify_hygiene(root: Path) -> int:
    count = 0
    for dp_s, dirnames, filenames in os.walk(root, followlinks=False):
        dp = Path(dp_s)
        for bad_dir in ("__pycache__", ".lake", ".venv"):
            require(bad_dir not in dirnames, f"cache dir found under {dp}: {bad_dir}")
        for dn in dirnames:
            require(not (dp / dn).is_symlink(), f"symlink dir found: {dp / dn}")
        for fn in filenames:
            p = dp / fn
            rel = str(p.relative_to(root))
            require(not p.is_symlink(), f"symlink file found: {rel}")
            require(fn != "STATUS.md" and not fn.startswith("README_" + "for_"), f"disallowed handover file: {rel}")
            require(not fn.endswith((".pyc", ".olean", ".o")), f"compiled artifact forbidden: {rel}")
            ext = p.suffix.lower()
            require(ext in ALLOWED_EXTENSIONS, f"disallowed extension: {rel}")
            if ext == "":
                require(fn in ALLOWED_BARE_NAMES, f"unexpected extensionless file: {rel}")
            size = p.stat().st_size
            require(size <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({size})")
            raw = p.read_bytes()
            require(b"\x00" not in raw, f"NUL byte in {rel}")
            text = raw.decode("utf-8")
            emails = EMAIL_RE.findall(text)
            require(not emails, f"email hit {emails} in {rel}")
            abs_hits = ABS_PATH_RE.findall(text)
            require(not abs_hits, f"absolute path hit {abs_hits} in {rel}")
            ip_hits = PRIVATE_IP_RE.findall(text)
            require(not ip_hits, f"private IP hit {ip_hits} in {rel}")
            if ext == ".py":
                ast.parse(text, filename=rel)
            count += 1
    return count


def main() -> int:
    root = Path(__file__).resolve().parent
    gates, tables = load_receipts(root)
    with tempfile.TemporaryDirectory(prefix="sym16_verify_") as td:
        tmp = Path(td)
        neg_circ = check_baseline(root, tmp)
        n_axioms, neg_lean = check_lean(root, tmp, gates["fiber"]["lean"]["axioms"])
    rc = verify_receipts(gates, tables)
    neg_rec = run_receipt_negative_controls(gates, tables)
    nfiles = verify_hygiene(root)

    total_neg = neg_circ + neg_lean + neg_rec
    print("S02 SYM16 VERIFICATION PASSED")
    print("Baseline: sym16.xag OK 16 26 4 65536 (Python + C++17)")
    print(
        f"Lean 4.36.0: {len(LEAN_MODULES)}/19 pure-Init modules compiled and leanchecker-replayed, "
        f"{n_axioms}/51 axioms matched"
    )
    print(
        f"Receipts: {rc['gates']}/10 gates ({rc['jobs']} cold jobs), "
        f"{rc['routes']} routes, {rc['used_tickets']}/50 paid tickets, 0 open exits"
    )
    print(f"Negative controls: {total_neg}/9 rejected ({neg_circ} circuit + {neg_lean} Lean + {neg_rec} receipt)")
    print(f"Hygiene: {nfiles} files checked, 0 violations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
