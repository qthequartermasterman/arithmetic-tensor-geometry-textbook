#!/usr/bin/env python3
"""List the modules and declarations of a copy of the Lean companion.

The gap report compares the lists of two versions to find what was removed. Each
line has a kind, `module` or `declaration`, a tab and a name. Private names and
names that Lean generates are left out.
"""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

# Declarations written in a file have a recorded position. So do their fields and
# constructors, and the functions on structures and inductive types skipped here.
LIST = """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let mut names : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`ATG).isPrefixOf modules[index.toNat]! do continue
    if isPrivateName name || name.isInternalDetail then continue
    if name.getString! ∈ ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType"] then continue
    if (← liftCoreM <| findDeclarationRanges? name).isSome then names := names.push name
  for name in names.qsort Name.lt do
    IO.println s!"declaration\\t{name}"
"""


def listing(lean):
    """Build the companion in the directory lean and return its lines."""
    files = [lean / "ATG.lean", *sorted((lean / "ATG").rglob("*.lean"))]
    modules = [".".join(path.relative_to(lean).with_suffix("").parts) for path in files]
    # Keep the output for errors only, so that it does not mix with the list.
    build = subprocess.run(["lake", "build"], cwd=lean, text=True, check=False,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if build.returncode:
        raise ValueError(f"{build.stdout}\nlake build failed in {lean}")
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "List.lean"
        source.write_text("import Lean\n" + "".join(f"import {name}\n" for name in modules) + LIST,
                          encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(source)], cwd=lean, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    lines = result.stdout.splitlines()
    if result.returncode or not all(re.fullmatch(r"declaration\t\S.*", line) for line in lines):
        raise ValueError(f"{result.stdout}{result.stderr}\ncould not list the declarations of {lean}")
    return [f"module\t{name}" for name in modules] + lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path, help="the lean directory of a copy of the repository")
    parser.add_argument("output", type=Path, help="written only if the list is complete")
    args = parser.parse_args()
    try:
        lines = listing(args.lean.resolve())
        args.output.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    print(f"Listed {sum(line.startswith('module') for line in lines)} modules and "
          f"{sum(line.startswith('declaration') for line in lines)} declarations of {args.lean}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
