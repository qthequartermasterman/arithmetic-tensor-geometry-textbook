"""Validate LaTeX registry records and emit the names Lean must verify."""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import sys


RECORD = re.compile(r"\\atgentry" + r"\{([^{}]*)\}" * 6)
STABLE_ID = re.compile(r"[a-z][a-z0-9-]*:[a-z0-9][a-z0-9-]*")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
ISSUE = re.compile(r"[1-9][0-9]*")


@dataclass(frozen=True)
class Entry:
    stable_id: str
    declaration: str
    kind: str
    number: str
    issue: str
    exercise: str


def read_entries(path):
    entries = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith(r"\atgentry"):
            match = RECORD.fullmatch(line)
            if match is None:
                raise ValueError(f"{path}:{number}: invalid correspondence record")
            entries.append(Entry(*match.groups()))
    if not entries:
        raise ValueError(f"{path}: no correspondence records")
    return entries


def validate(entries, release):
    errors = []
    exercises = {entry.stable_id for entry in entries if entry.kind == "exercise"}
    identifiers = Counter(entry.stable_id for entry in entries)
    solutions = Counter(entry.exercise for entry in entries if entry.kind == "solution")
    for stable_id, count in identifiers.items():
        if count > 1:
            errors.append(f"{stable_id}: duplicate stable ID")
    for entry in entries:
        location = entry.stable_id
        if not STABLE_ID.fullmatch(location):
            errors.append(f"{location}: invalid stable ID")
        if not LEAN_NAME.fullmatch(entry.declaration):
            errors.append(f"{location}: expected a qualified Lean name")
        if entry.kind not in {"object", "exercise", "solution"} or not entry.number:
            errors.append(f"{location}: invalid object kind or printed number")
        if entry.issue and not ISSUE.fullmatch(entry.issue):
            errors.append(f"{location}: expected a positive draft issue number")
        if release and entry.issue:
            errors.append(f"{location}: draft gap in release (issue #{entry.issue})")
        if entry.kind == "solution" and entry.exercise not in exercises:
            errors.append(f"{location}: expected a solutionfor reference to an exercise")
        if entry.kind != "solution" and entry.exercise:
            errors.append(f"{location}: solutionfor belongs in a solution")
    for exercise in sorted(exercises):
        if solutions[exercise] != 1:
            errors.append(f"{exercise}: expected one linked solution, found {solutions[exercise]}")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aux", type=Path)
    parser.add_argument("names", type=Path, help="output of exact names, one per line")
    parser.add_argument("--release", action="store_true", help="reject draft gaps")
    args = parser.parse_args()

    try:
        if args.aux.resolve() == args.names.resolve():
            raise ValueError("the LaTeX auxiliary file and the Lean name list must differ")
        entries = read_entries(args.aux)
        errors = validate(entries, args.release)
        if errors:
            for error in errors:
                print(error, file=sys.stderr)
            return 1
        names = sorted({entry.declaration for entry in entries if not entry.issue})
        args.names.write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    for entry in entries:
        if entry.issue:
            print(f"Pending {entry.stable_id} ({entry.kind} {entry.number}, issue #{entry.issue})")
    print(f"Checked {len(entries)} object records. Sent {len(names)} exact names to Lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
