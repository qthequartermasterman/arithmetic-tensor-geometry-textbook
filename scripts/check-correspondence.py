"""Validate LaTeX registry records and emit the names Lean must verify.

Beside the name list, write NAMES-sources.tsv, which maps each Lean name back to
the stable IDs, printed numbers and source lines that use it.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys


RECORD = re.compile(r"\\atgentry" + r"\{([^{}]*)\}" * 6)
GAP = re.compile(r"\\atggap" + r"\{([^{}]*)\}" * 3)
STABLE_ID = re.compile(r"[a-z][a-z0-9-]*:[a-z0-9][a-z0-9-]*")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
ISSUE = re.compile(r"[1-9][0-9]*")
KINDS = {"object", "exercise", "exercise-part", "solution", "assertion"}


@dataclass(frozen=True)
class Entry:
    stable_id: str
    declaration: str
    kind: str
    number: str
    exercise: str
    source: str

    def __str__(self):
        number = "unnumbered" if self.kind == "assertion" else self.number
        return f"{self.kind} {self.stable_id} ({number})"


@dataclass(frozen=True)
class DraftGap:
    stable_id: str
    issue: str
    source: str


def read_registry(path):
    entries = []
    gaps = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith(r"\atgentry"):
            match = RECORD.fullmatch(line)
            if match is None:
                raise ValueError(f"{path}:{number}: invalid correspondence record")
            entries.append(Entry(*match.groups()))
        elif line.startswith(r"\atggap"):
            match = GAP.fullmatch(line)
            if match is None:
                raise ValueError(f"{path}:{number}: invalid draft gap record")
            gaps.append(DraftGap(*match.groups()))
    if not entries:
        raise ValueError(f"{path}: no correspondence records")
    return entries, gaps


def validate(entries, gaps, release):
    errors = []
    exercises = {entry.stable_id for entry in entries if entry.kind == "exercise"}
    targets = {entry.stable_id for entry in entries
               if entry.kind in {"exercise", "exercise-part"}}
    first = {}
    solutions = defaultdict(list)

    def report(record, label, message):
        errors.append(f"{record.source}: {label}: {message}")

    for entry in entries:
        if entry.stable_id in first:
            other = first[entry.stable_id]
            report(entry, entry, f"duplicate stable ID, first used by {other} at {other.source}")
        else:
            first[entry.stable_id] = entry
        if entry.kind == "solution":
            solutions[entry.exercise].append(entry)
    for entry in entries:
        if not STABLE_ID.fullmatch(entry.stable_id):
            report(entry, entry, "invalid stable ID")
        if not LEAN_NAME.fullmatch(entry.declaration):
            report(entry, entry, f"expected a qualified Lean name, got {entry.declaration!r}")
        if entry.kind not in KINDS or not entry.number:
            report(entry, entry, "invalid object kind or printed number")
        if entry.kind == "solution" and entry.exercise not in targets:
            report(entry, entry, "expected a solutionfor reference to an exercise or exercise part, "
                                 f"got {entry.exercise!r}")
        if entry.kind == "exercise-part" and entry.exercise not in exercises:
            report(entry, entry, "expected a parent exercise")
        if entry.kind not in {"solution", "exercise-part"} and entry.exercise:
            report(entry, entry, "solutionfor belongs in a solution")
    for stable_id, entry in first.items():
        found = solutions[stable_id]
        if stable_id in targets and len(found) != 1:
            where = ", ".join(f"{item.stable_id} at {item.source}" for item in found)
            report(entry, entry, f"expected one linked solution, found {len(found)}"
                                 + (f": {where}" if where else ""))
    for gap in gaps:
        label = first.get(gap.stable_id, gap.stable_id or "unattached draft notice")
        if gap.stable_id and gap.stable_id not in first:
            report(gap, label, "draft gap refers to an unknown object")
        if not ISSUE.fullmatch(gap.issue):
            report(gap, label, "expected a positive draft issue number")
        elif release:
            report(gap, label, f"draft gap in release (issue #{gap.issue})")
    return errors


def write_names(path, entries, gaps):
    """Write the list Lean checks and the report that traces each name."""
    pending = {gap.stable_id for gap in gaps}
    names = sorted({entry.declaration for entry in entries if entry.stable_id not in pending})
    path.write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
    rows = sorted(
        (entry.declaration, entry.stable_id, entry.kind, entry.number, entry.source,
         "pending" if entry.stable_id in pending else "checked")
        for entry in entries
    )
    header = ("lean_name", "stable_id", "kind", "number", "source", "status")
    report_path(path).write_text(
        "".join("\t".join(row) + "\n" for row in [header, *rows]), encoding="utf-8"
    )
    return names


def report_path(names):
    return names.with_name(f"{names.stem}-sources.tsv")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aux", type=Path)
    parser.add_argument("names", type=Path, help="output of exact names, one per line")
    parser.add_argument("--release", action="store_true", help="reject draft gaps")
    args = parser.parse_args()

    try:
        if args.aux.resolve() in {args.names.resolve(), report_path(args.names).resolve()}:
            raise ValueError("the LaTeX auxiliary file and the Lean name list must differ")
        entries, gaps = read_registry(args.aux)
        errors = validate(entries, gaps, args.release)
        if errors:
            for error in errors:
                print(error, file=sys.stderr)
            return 1
        names = write_names(args.names, entries, gaps)
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    objects = {entry.stable_id: entry for entry in entries}
    for gap in gaps:
        label = objects.get(gap.stable_id, "unattached draft notice")
        print(f"{gap.source}: Pending {label} (issue #{gap.issue})")
    print(f"Checked {len(entries)} object records. Sent {len(names)} exact names to Lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
