"""Check each declaration's expected graph axioms and Lean's recorded transcript."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CORE = {"propext", "Classical.choice", "Quot.sound"}
WM1 = "GorskyKuske.watkins_mesner_theorem_1"
WM2 = "GorskyKuske.watkins_mesner_theorem_2"
GROUPS = {"core": set(), "wm1": {WM1}, "wm2": {WM2}, "wm1+wm2": {WM1, WM2}}
RECORD = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
)


def expected_groups():
    expected = {}
    group = None
    for line in (ROOT / "Audit.lean").read_text(encoding="utf-8").splitlines():
        if line.startswith("-- Dependencies: "):
            group = line.removeprefix("-- Dependencies: ")
            if group not in GROUPS:
                raise ValueError(f"Unknown dependency group {group!r}")
        elif line.startswith("#print axioms "):
            name = line.removeprefix("#print axioms ").strip()
            if group is None or name in expected:
                raise ValueError(f"Ungrouped or repeated declaration {name}")
            expected[name] = group
    if set(expected.values()) != set(GROUPS):
        raise ValueError("Missing dependency group in Audit.lean")
    return expected


def check_output(output, expected):
    pos = 0
    for name, group in expected.items():
        record = RECORD.match(output, pos)
        if not record or record[1] != name:
            raise ValueError(f"Expected {name}, found {output[pos:pos + 120]!r}")
        axioms = {word.strip() for word in (record[2] or "").split(",") if word.strip()}
        external = axioms - CORE
        if external != GROUPS[group]:
            raise ValueError(f"{name} expected {group}, found external axioms {sorted(external)}")
        pos = record.end()
    if pos != len(output):
        raise ValueError(f"Unexpected output after final declaration: {output[pos:pos + 120]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="save the verified Lean output")
    args = parser.parse_args()
    expected = expected_groups()
    run = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"], cwd=ROOT, capture_output=True,
        encoding="utf-8", check=False,
    )
    if run.returncode or run.stderr:
        sys.stderr.write(run.stdout + run.stderr)
        return run.returncode or 1
    check_output(run.stdout, expected)
    snapshot = ROOT / "AXIOM_AUDIT_OUTPUT.txt"
    if args.refresh:
        snapshot.write_text(run.stdout, encoding="utf-8", newline="\n")
    elif snapshot.read_text(encoding="utf-8") != run.stdout:
        raise ValueError("Saved transcript differs from Lean output. Inspect the change before refreshing.")
    counts = Counter(expected.values())
    print(f"Verified {len(expected)} declarations (" +
          ", ".join(f"{counts[group]} {group}" for group in GROUPS) + ").")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        sys.exit(str(error))
