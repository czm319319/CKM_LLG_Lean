#!/usr/bin/env python3
"""Check the Lean 4 formalization of the proofs of "Limits to (Machine) Learning".

Usage (paths are relative to the repository root; the script can be run from anywhere):
  python scripts/check.py                    build, then run all checks
  python scripts/check.py --skip-build       run the checks on an existing build
  python scripts/check.py --build-log PATH   write the build output to PATH
                                             (default: .lake/check-build.log)

Checks:
  1. `lake build` exits with code 0 and prints no `error:` line.
  2. No `sorry`, `admit` or `axiom` token in the Lean sources (LimitsToLearning/, Tools/ and
     the root modules); comments and docstrings are excluded.
  3. AxiomCheck.lean lists exactly the theorems of results.csv.
  4. Every theorem of results.csv exists, and `#print axioms` gives exactly
     [propext, Classical.choice, Quot.sound] for each.
  5. Named inputs: the hypotheses of each theorem whose type mentions a constant of
     `LimitsToLearning.Assumed` are used in its proof and are exactly the column `named_input`.
  6. The declarations whose name starts with `paper_` are exactly the theorems of results.csv.
Any error reported by a Lean subprocess fails the check. Prints CHECK PASSED on success and
exits with code 1 otherwise.
"""
from __future__ import annotations

import argparse
import collections
import csv
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results.csv"
AXIOM_FILE = ROOT / "AxiomCheck.lean"
COLUMNS = ["kind", "number", "part", "lean_name", "named_input"]
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMED = {
    "Hall–Heyde": "LimitsToLearning.Assumed.HallHeydeCor31",
    "Efron–Stein": "LimitsToLearning.Assumed.EfronStein",
    "Hornik": "LimitsToLearning.Assumed.Hornik1991Thm1L2",
}


# ----------------------------------------------------------------- sources

def strip_lean_comments(src: str) -> str:
    """Blank out comments and docstrings (nested /- -/ blocks, -- lines); keep strings and lines."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
        elif src.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def lean_sources() -> list[Path]:
    files = sorted((ROOT / "LimitsToLearning").rglob("*.lean")) + sorted((ROOT / "Tools").rglob("*.lean"))
    return files + [p for p in (ROOT / "LimitsToLearning.lean", ROOT / "Tools.lean") if p.exists()]


_FORBIDDEN_RE = re.compile(r"\b(sorry|admit)\b|(?:^|\s)(axiom)\s", re.M)


def forbidden_tokens() -> list[str]:
    hits = []
    for f in lean_sources():
        code = strip_lean_comments(f.read_text(encoding="utf-8"))
        for m in _FORBIDDEN_RE.finditer(code):
            pos = m.start(1) if m.group(1) else m.start(2)
            line = code.count("\n", 0, pos) + 1
            hits.append(f"{f.relative_to(ROOT).as_posix()}:{line}: {m.group(1) or m.group(2)}")
    return hits


def load_results() -> list[dict[str, str]]:
    with RESULTS.open(newline="", encoding="utf-8") as fh:
        reader = csv.DictReader(fh)
        if reader.fieldnames != COLUMNS:
            raise SystemExit(f"results.csv columns {reader.fieldnames} != {COLUMNS}")
        return [dict(r) for r in reader]


def axiom_file_names() -> tuple[list[str], list[str]]:
    names, errs = [], []
    text = AXIOM_FILE.read_text(encoding="utf-8")
    for line in strip_lean_comments(text).splitlines():
        m = re.match(r"\s*#print\s+axioms\s+(\S+)\s*$", line)
        if m:
            names.append(m.group(1))
        elif line.strip() and line.strip() != "import LimitsToLearning":
            errs.append(f"AxiomCheck.lean: unexpected line {line.strip()!r}")
    if not re.search(r"^import LimitsToLearning\s*$", text, re.M):
        errs.append("AxiomCheck.lean does not import LimitsToLearning")
    return names, errs


# ----------------------------------------------------------------- Lean

def run_lean(path: Path) -> tuple[str, list[str]]:
    """Run `lake env lean path`; return its output and any errors."""
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=7200)
    out = p.stdout + p.stderr
    errs = []
    if p.returncode != 0 or re.search(r"\berror:", out):
        lines = [l for l in out.splitlines() if re.search(r"\berror:", l)]
        errs.append(f"Lean reported an error on {path.name} (exit code {p.returncode}):\n"
                    + "\n".join(lines[:40]))
    return out, errs


def lake_build(log: Path) -> list[str]:
    log.parent.mkdir(parents=True, exist_ok=True)
    tail: collections.deque[str] = collections.deque(maxlen=40)
    n_err = 0
    with log.open("w", encoding="utf-8") as fh:
        p = subprocess.Popen(["lake", "build"], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        assert p.stdout is not None
        for line in p.stdout:
            if "module system" in line:
                continue
            fh.write(line)
            tail.append(line.rstrip("\n"))
            if re.search(r"\berror:", line):
                n_err += 1
        code = p.wait()
    if code != 0 or n_err:
        return [f"lake build failed (exit code {code}, {n_err} error lines; log {log}):\n"
                + "\n".join(tail)]
    return []


def print_axioms(names: list[str]) -> tuple[dict[str, set[str]], list[str]]:
    out, errs = run_lean(AXIOM_FILE)
    result: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        result[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        result[m.group(1)] = set()
    errs += [f"#print axioms gave no answer for {n}" for n in names if n not in result]
    return result, errs


_PAPER_DECLS = """
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.constants.map₁.fold (init := (#[] : Array Name)) fun acc n _ =>
    match n with
    | .str _ s =>
      if n.getRoot == `LimitsToLearning && s.startsWith "paper_" && !n.isInternal then acc.push n
      else acc
    | _ => acc
  for n in names do
    IO.println s!"PAPER_DECL {n}"
"""


def named_inputs_and_paper_decls(names: list[str]):
    """theorem -> [(binder, constants, used-flag)], and the set of `paper_*` declarations."""
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "NamedInputsCheck.lean"
        f.write_text("import LimitsToLearning\nimport Tools.NamedInputs\n"
                     + "".join(f"#named_inputs {n}\n" for n in names) + _PAPER_DECLS,
                     encoding="utf-8")
        out, errs = run_lean(f)
    res: dict[str, list[tuple[str, set[str], str]]] = {n: [] for n in names}
    for m in re.finditer(r"NAMED_INPUT (\S+) (\S+) (used|UNUSED|NO-LAMBDA) \[([^\]]*)\]", out):
        consts = {c.strip() for c in m.group(4).split(",") if c.strip()}
        res.setdefault(m.group(1), []).append((m.group(2), consts, m.group(3)))
    done = set(re.findall(r"NAMED_INPUTS_END (\S+)", out))
    errs += [f"named-inputs command gave no answer for {n}" for n in names if n not in done]
    paper = set(re.findall(r"PAPER_DECL (\S+)", out))
    if not paper:
        errs.append("no paper_* declarations reported")
    return res, paper, errs


# ----------------------------------------------------------------- main

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--skip-build", action="store_true", help="do not run lake build")
    ap.add_argument("--build-log", type=Path, default=ROOT / ".lake" / "check-build.log",
                    help="file for the build output")
    args = ap.parse_args(argv)
    problems: list[str] = []

    rows = load_results()
    names = [r["lean_name"] for r in rows]
    dup = sorted(n for n, c in collections.Counter(names).items() if c > 1)
    problems += [f"results.csv: {n} appears more than once" for n in dup]
    for r in rows:
        if r["named_input"] and r["named_input"] not in NAMED:
            problems.append(f"results.csv: unknown named_input {r['named_input']!r} for {r['lean_name']}")
    print(f"[results] {len(rows)} theorems for "
          f"{len({(r['kind'], r['number']) for r in rows})} numbered results")

    if not args.skip_build:
        problems += lake_build(args.build_log)
        print(f"[build] done (log: {args.build_log})")

    hits = forbidden_tokens()
    problems += [f"forbidden token {h}" for h in hits]
    print(f"[tokens] {len(hits)} sorry/admit/axiom tokens")

    listed, errs = axiom_file_names()
    problems += errs
    if sorted(listed) != sorted(names):
        problems.append(f"AxiomCheck.lean lists {len(listed)} names; missing "
                        f"{sorted(set(names) - set(listed))}, extra {sorted(set(listed) - set(names))}")
    print(f"[axiom file] {len(listed)} #print axioms lines")

    axioms, errs = print_axioms(names)
    problems += errs
    for n in names:
        if n in axioms and axioms[n] != STD_AXIOMS:
            problems.append(f"{n}: axioms {sorted(axioms[n])} (expected {sorted(STD_AXIOMS)})")
    print(f"[axioms] {len(axioms)} theorems checked")

    named, paper, errs = named_inputs_and_paper_decls(names)
    problems += errs
    for r in rows:
        n = r["lean_name"]
        declared: set[str] = set()
        for binder, consts, flag in named.get(n, []):
            declared |= consts
            if flag != "used":
                problems.append(f"{n}: named-input hypothesis {binder} is {flag} in the proof")
        expected = {NAMED[r["named_input"]]} if r["named_input"] in NAMED else set()
        if declared != expected:
            problems.append(f"{n}: named inputs in Lean {sorted(declared)} != results.csv {sorted(expected)}")
    print(f"[named inputs] {len(names)} theorems checked")

    if paper != set(names):
        problems.append(f"paper_* declarations differ from results.csv: not in results.csv "
                        f"{sorted(paper - set(names))}, not in Lean {sorted(set(names) - paper)}")
    print(f"[paper_* set] {len(paper)} declarations")

    for p in problems:
        print("PROBLEM:", p)
    print("CHECK PASSED" if not problems else f"CHECK FAILED ({len(problems)} problems)")
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
