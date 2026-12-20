#!/usr/bin/env python3
"""Generate/check the untrusted finite-order inputs for equilateral certificates.

Lean proves each generated clause from OrderConditions and reconstructs the LRAT
proof as ordinary proof terms. Neither this script nor CaDiCaL is trusted.
Use --emit DIM POINTS PREFIX to generate a research instance, optionally --solve.
Run solvers inside the documented 16 GiB systemd scope.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates" / "equilateral"


def instance(dimension: int, points: int) -> dict:
    if dimension < 1 or points < 1:
        raise ValueError("Dimension and point count must be positive")
    atoms: dict[tuple[int, int, int], int] = {}
    gates: dict[int, tuple[str, tuple[int, ...]]] = {}
    cache: dict[tuple[str, tuple[int, ...]], int] = {}
    clauses: list[list[int]] = []
    reasons: list[list] = []
    next_id = 1

    def atom(k: int, i: int, j: int) -> int:
        nonlocal next_id
        key = (k, i, j)
        if key not in atoms:
            atoms[key] = next_id
            next_id += 1
        return atoms[key]

    def clause(literals: list[int], reason: list) -> None:
        clauses.append(literals)
        reasons.append(reason)

    def gate(operation: str, inputs: list[int]) -> int:
        nonlocal next_id
        key = (operation, tuple(inputs))
        if key in cache:
            return cache[key]
        result = next_id
        next_id += 1
        cache[key] = result
        gates[result] = key
        if operation == "and":
            for value in inputs:
                clause([-result, value], ["gate", result])
            clause([result] + [-value for value in inputs], ["gate", result])
        else:
            for value in inputs:
                clause([result, -value], ["gate", result])
            clause([-result] + inputs, ["gate", result])
        return result

    def separation(a: list[int], b: list[int]) -> int:
        return gate("or", [
            gate("and", [atom(k, i, j) for i in left for j in right])
            for k in range(dimension) for left, right in [(a, b), (b, a)]
        ])

    for i, j in itertools.combinations(range(points), 2):
        clause([-atom(0, j, i)], ["sorted", i, j])
    for k in range(dimension):
        for i, j in itertools.combinations(range(points), 2):
            clause([-atom(k, i, j), -atom(k, j, i)], ["asymm", k, i, j])
        for i, j, l in itertools.permutations(range(points), 3):
            clause([-atom(k, i, j), -atom(k, j, l), atom(k, i, l)],
                   ["trans", k, i, j, l])
            clause([atom(k, i, j), atom(k, j, l), -atom(k, i, l)],
                   ["negTrans", k, i, j, l])
    for i, j in itertools.combinations(range(points), 2):
        clause([atom(k, a, b) for k in range(dimension) for a, b in [(i, j), (j, i)]],
               ["distinct", i, j])
    for q in itertools.combinations(range(points), 4):
        stars = [separation([a], [b for b in q if b != a]) for a in q]
        pairs = [separation([q[0], a], [b for b in q if b not in [q[0], a]])
                 for a in q[1:]]
        for kind, group in [("star", stars), ("pair", pairs)]:
            for i, value in enumerate(group[1:], 1):
                clause([-group[0], value], [kind, list(q), i, True, group[0], value])
                clause([group[0], -value], [kind, list(q), i, False, group[0], value])
    return {
        "n": points, "d": dimension,
        "atoms": {str(value): list(key) for key, value in atoms.items()},
        "gates": {str(key): [op, list(values)] for key, (op, values) in gates.items()},
        "clauses": clauses, "reasons": reasons,
    }


def write_instance(prefix: Path, data: dict) -> None:
    prefix.parent.mkdir(parents=True, exist_ok=True)
    variables = max(map(int, list(data["atoms"]) + list(data["gates"])))
    clauses = data["clauses"]
    prefix.with_suffix(".cnf").write_text(
        f"p cnf {variables} {len(clauses)}\n" +
        "\n".join(" ".join(map(str, c)) + " 0" for c in clauses) + "\n"
    )
    prefix.with_suffix(".json").write_text(json.dumps(data, separators=(",", ":")) + "\n")


def trim(prefix: Path, output: Path) -> None:
    data = json.loads(prefix.with_suffix(".json").read_text())
    initial = len(data["clauses"])
    steps = {}
    last = None
    for line in prefix.with_suffix(".lrat").read_text().splitlines():
        tokens = line.split()
        if not tokens or tokens[1] == "d":
            continue
        separator = tokens.index("0")
        identifier = int(tokens[0])
        literals = list(map(int, tokens[1:separator]))
        hints = list(map(int, tokens[separator + 1:-1]))
        if any(h < 0 for h in hints):
            raise ValueError("RAT steps are not supported by the proof importer")
        steps[identifier] = (literals, hints)
        if not literals:
            last = identifier
    if last is None:
        raise ValueError("No empty clause: this is not an unsatisfiability certificate")
    used, todo = set(), [last]
    while todo:
        identifier = todo.pop()
        if identifier in used:
            continue
        used.add(identifier)
        if identifier > initial:
            todo.extend(steps[identifier][1])
    roots = sorted(i for i in used if i <= initial)
    derived = sorted(i for i in used if i > initial)
    renumber = {old: new + 1 for new, old in enumerate(roots + derived)}
    data["clauses"] = [data["clauses"][i - 1] for i in roots]
    data["reasons"] = [data["reasons"][i - 1] for i in roots]
    write_instance(output, data)
    output.with_suffix(".lrat").write_text("\n".join(
        f"{renumber[i]} " + " ".join(map(str, steps[i][0])) + " 0 " +
        " ".join(str(renumber[h]) for h in steps[i][1]) + " 0"
        for i in derived
    ) + "\n")


def check() -> None:
    manifest = json.loads((DATA / "manifest.json").read_text())
    for name, expected in manifest["sha256"].items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Certificate freshness check failed: {name}")
    for stem in ["two", "three", "four"]:
        data = json.loads((DATA / f"{stem}.json").read_text())
        expected = instance(data["d"], data["n"])
        for key in ["atoms", "gates"]:
            if data[key] != expected[key]:
                raise ValueError(f"Unexpected {stem} {key}")
        lines = (DATA / f"{stem}.cnf").read_text().splitlines()
        clauses = [list(map(int, line.split()[:-1])) for line in lines[1:]]
        allowed = {(tuple(c), json.dumps(r)) for c, r in
                   zip(expected["clauses"], expected["reasons"], strict=True)}
        for clause, reason in zip(clauses, data["reasons"], strict=True):
            if (tuple(clause), json.dumps(reason)) not in allowed:
                raise ValueError(f"Unexpected {stem} input clause")
    print("Equilateral certificate hashes and geometric input schemas agree.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--emit", nargs=3, metavar=("DIM", "POINTS", "PREFIX"))
    parser.add_argument("--solve", action="store_true")
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--trim", nargs=2, metavar=("PREFIX", "OUTPUT"))
    args = parser.parse_args()
    if args.check:
        check()
    elif args.trim:
        trim(*(Path(p) for p in args.trim))
    elif args.emit:
        d, m, output = args.emit
        prefix = Path(output)
        data = instance(int(d), int(m))
        write_instance(prefix, data)
        print(f"Wrote {len(data['clauses'])} necessary order constraints to {prefix}.cnf", flush=True)
        if args.solve:
            result = subprocess.run([
                "lake", "env", "cadical", "-q", "--lrat", "--no-binary", "-t", str(args.timeout),
                str(prefix.with_suffix(".cnf")), str(prefix.with_suffix(".lrat")),
            ], cwd=ROOT, text=True, capture_output=True, check=False)
            prefix.with_suffix(".solver.log").write_text(result.stdout + result.stderr)
            status = {10: "SAT", 20: "UNSAT", 0: "UNKNOWN"}.get(result.returncode, "ERROR")
            print(f"Solver status: {status}. The solver log is exploratory, not a Lean proof.")
            if status == "ERROR":
                raise RuntimeError(result.stderr)
    else:
        parser.error("Choose --check, --emit, or --trim")


if __name__ == "__main__":
    main()
