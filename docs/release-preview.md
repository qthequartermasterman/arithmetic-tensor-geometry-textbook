# Local draft release preview

This is a dry run for [issue #7](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/7). It builds draft artifacts from one committed tree on your machine. Install Python 3.9 or later, Git, Tectonic 0.17.0 (the version CI uses; the script records the version but does not enforce it), and Elan, which selects the Lean toolchain named in the snapshot. Tectonic may need network access for uncached TeX bundle files, Elan for the toolchain, and Lake for dependencies.

From the repository root, choose a new output directory:

```sh
python3 scripts/preview-release.py 0.1.0 /tmp/atg-preview --ref HEAD
```

The version must be `0.x.y` with nonnegative integer components and no leading zeroes. `--ref` defaults to `HEAD`. The command resolves the ref to a commit, creates a Git source archive, and builds the PDF and Lean audit from an isolated extraction of that archive. Uncommitted and untracked files are not part of the build. The preview script itself is the copy you run, so commit changes to it before relying on a result. The snapshot must contain the book build and audit scripts.

The destination must not already exist; its parent is created if needed. Builds use a temporary directory beside the destination, which is removed when a build fails or is interrupted with Ctrl-C. A killed process can leave a `.atg-preview-*` directory there. A completed output directory appears only after all checks pass, and existing files are never overwritten. When a step fails, the last 30 lines of its log are printed and the full log is discarded with the temporary directory.

If `lean/lake-manifest.json` lists a package named `mathlib`, the command runs `lake exe cache get` before the Lean audit. This downloads dependencies and compiled Mathlib files and needs several gigabytes of free space beside the destination.

## Output

- `atg-VERSION-source.tar`: every file tracked at the commit, under `atg-VERSION-source/`.
- `atg-VERSION.pdf`: the manuscript PDF.
- `PENDING.txt`: the draft notices recovered from the LaTeX log.
- `book-build.log`, `latex.log`, `lean-audit.log`, and `mathlib-cache.log` when Mathlib is used. Logs can contain local paths, so read them before sharing.
- `manifest.json`: commit, version, Lean toolchain, Lake dependency manifest, tool versions, checksums and the checks that ran.

The LaTeX and Lean sources are distributed as one archive. The book build, the Lean audit and the correspondence check refer to each other's files, so one archive from one commit keeps them matching and can be built as extracted. Separate archives would not build on their own. External dependencies are not included; the manifest records the Lean toolchain and Lake dependency revisions. The TeX bundle's content digest is not pinned or recorded, and the archive's checksum may differ between Git versions.

## Release checklist

Version tags are `vX.Y.Z`. Drafts, including the first full draft, use `v0.x.y`. `v1.0.0` is reserved for the first publishable edition.

For every release:

1. **Commit.** Choose a commit on `main` whose GitHub Actions checks pass. Run the preview from that commit.
2. **Review.** Record who reviewed mathematical correctness, proof correspondence, accessibility to undergraduates, exercises and typesetting, and what remains. Read the built PDF.
3. **Sources.** Check that citations have precise locators at recorded revisions and that corrections to those sources have been looked for.
4. **Licenses.** Check that `LICENSE` is included and that all third-party material in the sources and PDF has a compatible license and required attribution.
5. **Changes.** Summarize the changes since the preceding release (for example, from `git log PREVIOUS_TAG..COMMIT`). For the first release, say so.
6. **Pending items.** Compare `PENDING.txt` with the PDF and the issue tracker. A draft must be labelled as a draft and disclose every unresolved item.
7. **Record.** Keep the commit, manifest and checksums with the release notes.

Version 1.0.0 and later also require complete review and no pending items, proof gaps, failed builds, failed correspondence review or failed audits.

## What the dry run does not do

- It creates no tag, GitHub release or upload, and it grants no publishing permissions. There is no publishing workflow.
- It accepts only `0.x.y`, so it cannot produce a publishable edition. It does not run the correspondence check's `--release` mode.
- It does not check review, sources, licenses or changes since the last release. A successful run does not establish mathematical correspondence or readiness to publish.
- It does not stamp the version or a draft label into the PDF.
- It does not check that the ref is a tag or is on `main`.
