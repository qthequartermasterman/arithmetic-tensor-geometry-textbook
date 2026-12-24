#!/usr/bin/env python3
"""Reject Lean files that the companion's build and audit would silently skip.

This checks where files are, not whether their proofs are valid. That is the job
of lean/check-axioms.sh.
"""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
# Lean files that are deliberately not modules of the companion.
EXEMPT = {
    "lean/Audit.lean",  # Appended to a generated file by check-axioms.sh.
    "lean/lakefile.lean",
    "tests/review-fixture/ReviewFixture.lean",  # Has planted errors for reviewers.
}


def lean_files():
    """List tracked and new files, leaving out ignored ones such as .lake/."""
    listing = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.lean"],
        cwd=ROOT, check=True, stdout=subprocess.PIPE,
    ).stdout
    names = {name for name in listing.decode().split("\0") if name}
    # A file deleted but not yet staged is still listed.
    return sorted(name for name in names if (ROOT / name).is_file() or (ROOT / name).is_symlink())


def main():
    errors = []
    modules = 0
    for name in lean_files():
        if name in EXEMPT:
            continue
        if name != "lean/ATG.lean" and not name.startswith("lean/ATG/"):
            errors.append(f"{name}: outside lean/ATG/, so it is neither built nor audited")
        elif (ROOT / name).is_symlink():
            errors.append(f"{name}: symbolic link, which the audit skips")
        else:
            modules += 1
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print("Move solutions and proofs into lean/ATG/.", file=sys.stderr)
        return 1
    print(f"Found {modules} companion modules and no stray Lean files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
