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


def repository_files():
    """List tracked and new files and links, but not ignored ones such as .lake/.

    Git reports a linked directory as one entry and does not look inside it.
    """
    listing = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
        cwd=ROOT, check=True, stdout=subprocess.PIPE,
    ).stdout
    names = {name for name in listing.decode().split("\0") if name}
    # A file deleted but not yet staged is still listed.
    return sorted(name for name in names if (ROOT / name).is_file() or (ROOT / name).is_symlink())


def submodules():
    """List Git submodules. Git records only a commit for each, not its files."""
    listing = subprocess.run(["git", "ls-files", "-z", "--stage"], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE).stdout
    # Each entry is "mode object stage<tab>path". Mode 160000 marks a submodule.
    return sorted(entry.split("\t", 1)[1] for entry in listing.decode().split("\0")
                  if entry.startswith("160000 "))


def main():
    names = repository_files()
    # Every listed path and its parents: a link to one of these hides nothing.
    listed = {path for name in names for path in (ROOT / name, *(ROOT / name).parents)
              if path.is_relative_to(ROOT)}
    errors = [f"{name}: Git submodule, so Lean files there would go unchecked" for name in submodules()]
    modules = 0
    for name in names:
        path = ROOT / name
        in_library = name in {"lean/ATG", "lean/ATG.lean"} or name.startswith("lean/ATG/")
        # Check links first: an exemption covers a file's place, not a substitute.
        if path.is_symlink():
            if in_library or name.endswith(".lean"):
                errors.append(f"{name}: symbolic link, so the build or audit could miss proofs")
            elif path.resolve() not in listed:
                errors.append(f"{name}: symbolic link to files that Git does not list, "
                              "so Lean files there would go unchecked")
        elif not name.endswith(".lean") or name in EXEMPT:
            continue
        elif in_library:
            modules += 1
        else:
            errors.append(f"{name}: outside lean/ATG/, so it is neither built nor audited")
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print("Use regular files, and put solutions and proofs in lean/ATG/.", file=sys.stderr)
        return 1
    print(f"Found {modules} companion modules and no stray Lean files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
