#!/usr/bin/env python3
"""Report draft gaps, and which manuscript objects have a checked Lean declaration.

Run after scripts/build-book.sh and lean/check-axioms.sh. A draft may have gaps,
so they do not fail this check. For strict mode, use check-correspondence.py
--release. A notice whose tracking issue is not open does fail.
"""

import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location(
    "check_correspondence", Path(__file__).with_name("check-correspondence.py"))
registry = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = registry
spec.loader.exec_module(registry)

REQUESTED = re.compile(r"Requested (\S+): \[")


class Document:
    """One built document: its registry records and the source they came from."""

    def __init__(self, root, name, folder):
        self.folder = root / folder
        self.entries, gaps = registry.read_registry(root / f"book/build/{name}.aux")
        self.ids = {entry.stable_id for entry in self.entries}
        left = Counter(gap.source for gap in gaps)
        self.gaps = []
        for gap in gaps:
            self.gaps.append({"id": gap.stable_id, "issue": int(gap.issue), "source": gap.source,
                              "reason": self.reason(gap.source, left[gap.source])})
            left[gap.source] -= 1

    def reason(self, source, position):
        """Read the text of a notice, given its position from the end of its line.

        LaTeX reports the line where a notice ends, or where a command ends that
        has the notice in its argument. So several notices can share a line.
        """
        name, line = source.rsplit(":", 1)
        text = "".join((self.folder / name).read_text(encoding="utf-8")
                       .splitlines(keepends=True)[:int(line)])
        # Drop comments, but keep escaped characters such as \%.
        text = re.sub(r"(\\.)|%[^\n]*", lambda match: match[1] or "", text)
        starts = [match.end() for match in re.finditer(r"\\draftgap\s*\{", text)]
        if len(starts) < position:
            raise ValueError(f"{source}: could not find the draft notice")
        begin, depth = starts[-position], 1
        for match in re.finditer(r"\\.|[{}]", text[begin:]):
            depth += {"{": 1, "}": -1}.get(match[0], 0)
            if depth == 0:
                return " ".join(text[begin:begin + match.start()].split())
        raise ValueError(f"{source}: could not read the draft notice")


def gap_key(gap):
    # A notice in prose has no ID, so its wording has to identify it.
    return gap["id"] or gap["reason"], gap["issue"]


def missing_from(gaps, others):
    """Return the gaps that others lacks, counting repeated notices."""
    spare = Counter(map(gap_key, others))
    result = []
    for gap in gaps:
        if spare[gap_key(gap)]:
            spare[gap_key(gap)] -= 1
        else:
            result.append(gap)
    return result


def compare(current, base):
    section = {"pending": current.gaps, "added": None, "resolved": None, "removed": None}
    if base:
        gone = missing_from(base.gaps, current.gaps)
        section["added"] = missing_from(current.gaps, base.gaps)
        # Deleting an object also deletes its notice, but does not do the work.
        section["resolved"] = [gap for gap in gone if not gap["id"] or gap["id"] in current.ids]
        section["removed"] = sorted(base.ids - current.ids)
    return section


def read_declarations(path):
    """Read a list written by lean-declarations.py, as names by kind."""
    names = {"module": set(), "declaration": set()}
    for line in path.read_text(encoding="utf-8").splitlines():
        kind, separator, name = line.partition("\t")
        if not separator or not name or kind not in names:
            raise ValueError(f"{path}: invalid line {line!r}")
        names[kind].add(name)
    if not all(names.values()):
        raise ValueError(f"{path}: no modules or no declarations")
    return names


def removed_from_lean(current, base):
    """Compare names only, so a declaration moved to another module is not removed."""
    if not base:
        return "Not compared with a base.", None
    if not base.is_file():
        return "Base unavailable: it did not build, or it has other dependencies.", None
    now, before = read_declarations(current), read_declarations(base)
    return "Compared by name.", {f"{kind}s": sorted(before[kind] - now[kind]) for kind in now}


def check_issues(gaps):
    """Add each issue's title to its gaps, and return a problem for each bad one."""
    problems = []
    for number in sorted({gap["issue"] for gap in gaps}):
        using = [gap for gap in gaps if gap["issue"] == number]
        result = subprocess.run(["gh", "api", f"repos/{{owner}}/{{repo}}/issues/{number}"],
                                cwd=ROOT, capture_output=True, text=True, check=False)
        if result.returncode:
            if not re.search(r"HTTP (404|410)", result.stderr):
                raise ValueError(f"could not look up issue #{number}: {result.stderr.strip()}")
            fault = "does not exist"
        else:
            issue = json.loads(result.stdout)
            for gap in using:
                gap["issue_title"] = issue["title"]
            fault = ("is a pull request" if "pull_request" in issue
                     else "is closed" if issue["state"] != "open" else None)
        if fault:
            problems += [f"{gap['source']}: draft notice names issue #{number}, which {fault}"
                         for gap in using]
    return problems


def statuses(document, audited):
    """Compiled means the named declaration passed the audit, not that it was reviewed."""
    pending = {gap["id"] for gap in document.gaps}
    objects = []
    for entry in document.entries:
        status = "pending" if entry.stable_id in pending else "compiled"
        if status == "compiled" and entry.declaration not in audited:
            raise ValueError(f"{entry.source}: {entry.declaration} is not in the Lean audit; "
                             "rerun it with the current name list")
        objects.append({"id": entry.stable_id, "kind": entry.kind, "number": entry.number,
                        "declaration": entry.declaration, "source": entry.source,
                        "status": status})
    return objects


def markdown(report):
    lines = ["# Draft gaps", "", report["comparison"], ""]

    def section(title, items, empty="None."):
        lines.extend([f"## {title}", "", *([f"- {item}" for item in items] or [empty]), ""])

    def describe(gap):
        title = f" ({gap['issue_title']})" if "issue_title" in gap else ""
        return f"`{gap['source']}` {gap['id'] or 'prose'}: {gap['reason']}. Issue #{gap['issue']}{title}"

    if report["problems"]:
        section("Problems", report["problems"])
    counts = Counter(row["status"] for row in report["objects"])
    section("Objects in the manuscript", [
        f"Lean declaration checked: {counts['compiled']}", f"Pending: {counts['pending']}"])
    lines.extend(["A checked declaration has not necessarily been compared with the text.", ""])
    for name in ("manuscript", "fixture"):
        part = report[name]
        if part["added"] is not None:
            for change in ("added", "resolved"):
                section(f"Gaps {change} in the {name}", map(describe, part[change]))
            section(f"Objects removed from the {name}", part["removed"])
    lean = report["lean"]
    if lean["removed"] is None:
        section("Removed from the Lean companion", [], lean["comparison"])
    else:
        for kind, names in lean["removed"].items():
            section(f"Lean {kind} removed", [f"`{name}`" for name in names])
    section("All gaps in the manuscript", map(describe, report["manuscript"]["pending"]))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, required=True,
                        help="saved output of lean/check-axioms.sh book/build/lean-names.txt")
    parser.add_argument("--base", type=Path,
                        help="copy of the base repository, with its built book and its commit "
                             "in built-commit.txt. Without that file the base is unavailable")
    parser.add_argument("--check-issues", action="store_true",
                        help="look up each tracking issue with the gh command")
    parser.add_argument("--lean", type=Path, help="output of lean-declarations.py for this version")
    parser.add_argument("--lean-base", type=Path,
                        help="the same for the base. Without that file the base is unavailable")
    args = parser.parse_args()
    if args.lean_base and not args.lean:
        parser.error("--lean-base needs --lean")
    try:
        manuscript, fixture = (Document(ROOT, *place) for place in
                               (("main", "book"), ("scaffold", "book/fixtures")))
        bases, base, comparison = (None, None), None, "Not compared with a base."
        marker = args.base / "built-commit.txt" if args.base else None
        if marker and not marker.is_file():
            # The change under test may be the one that repairs the base.
            comparison = "Base unavailable: its book did not build, so nothing was compared."
        elif marker:
            base = marker.read_text(encoding="utf-8").strip()
            comparison = f"Compared with {base}."
            bases = (Document(args.base, "main", "book"),
                     Document(args.base, "scaffold", "book/fixtures"))
        audit = args.audit.read_text(encoding="utf-8")
        if "depends on forbidden axiom" in audit:
            raise ValueError(f"{args.audit}: the Lean audit failed")
        audited = set(REQUESTED.findall(audit))
        objects = statuses(manuscript, audited)
        lean_comparison, lean_removed = removed_from_lean(args.lean, args.lean_base)
        # The fixture's notices are permanent samples, so their issue may close.
        problems = check_issues(manuscript.gaps) if args.check_issues else []
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    report = {
        "schema": 1,
        "base": base,
        "comparison": comparison,
        "issues_checked": args.check_issues,
        "problems": problems,
        "manuscript": compare(manuscript, bases[0]),
        "fixture": compare(fixture, bases[1]),
        "lean": {"comparison": lean_comparison, "removed": lean_removed},
        "objects": objects,
    }
    build = ROOT / "book/build"
    (build / "gap-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (build / "gap-report.md").write_text(markdown(report), encoding="utf-8")
    for problem in problems:
        print(problem, file=sys.stderr)
    print(f"{comparison} {len(manuscript.gaps)} gaps in the manuscript. See book/build/gap-report.md.")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
