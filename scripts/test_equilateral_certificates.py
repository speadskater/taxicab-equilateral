#!/usr/bin/env python3
"""Check that the certificate importer rejects invalid or missing LRAT proofs."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates" / "equilateral"


def main() -> None:
    (ROOT / ".cache").mkdir(exist_ok=True)
    probes = [
        ("missing refutation", "", "does not derive the empty clause"),
        ("invalid propagation", "132 0 1 0\n", "Invalid LRAT step"),
    ]
    for description, proof, expected in probes:
        with tempfile.TemporaryDirectory(prefix="equilateral-negative-", dir=ROOT / ".cache") as tmp:
            directory = Path(tmp)
            for suffix in ["json", "cnf"]:
                (directory / f"input.{suffix}").write_bytes((DATA / f"two.{suffix}").read_bytes())
            (directory / "input.lrat").write_text(proof)
            source = directory / "Reject.lean"
            source.write_text(
                "import TaxicabEquilateral.Certificate\n"
                "set_option maxRecDepth 100000\n"
                "set_option maxHeartbeats 0\n"
                "-- Exercise the proof importer with deliberately invalid certificate data.\n"
                "open TaxicabEquilateral.Certificate\n"
                "equilateral_certificate rejected\n"
                '  (include_str "input.json")\n'
                '  (include_str "input.cnf")\n'
                '  (include_str "input.lrat")\n'
            )
            result = subprocess.run(
                ["lake", "env", "lean", "-j1", "-M4096", str(source)],
                cwd=ROOT, text=True, capture_output=True, check=False, timeout=180,
            )
            output = result.stdout + result.stderr
            if result.returncode == 0 or expected not in output:
                raise RuntimeError(f"Failed to reject {description}:\n{output}")
            print(f"Correctly rejected {description}.", flush=True)


if __name__ == "__main__":
    main()
