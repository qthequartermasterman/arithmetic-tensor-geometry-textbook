# Releases

Releases are built and published by `.github/workflows/release.yml` ([issue #7](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/7)). The same build runs locally.

## The release workflow

- **Dry run.** Start the workflow by hand with a version, or open a pull request that touches the release files. Every push to `main` runs it too, so a change that breaks the release build shows up before a tag. The `Build release files` job runs `scripts/preview-release.py` with read-only permissions and uploads the source archive, PDF, dependency manifest, gap report and logs as the `release-files` artifact. Nothing is published. A dry run of `1.0.0` shows what still blocks it.
- **Release.** Pushing a `v*` tag runs the same build and then `Publish release`, the only job with `contents: write`. It checks the files against their manifest, and requires the tag to match the version, to point to the commit that was built and to be on `main`. It never creates a tag or replaces a release.
- **Drafts.** Every `0.x.y` release is marked as a prerelease. Its notes list the draft notices and incomplete reviews.
- **Publishable editions.** Version 1.0.0 and later is refused if the manuscript has a draft notice or a gap in its correspondence registry, if a review is incomplete, or if the book build or the Lean audit fails.

A tag runs the workflow and scripts of the commit it points to, so whoever can push a `v*` tag can also change these rules in that commit. Restrict who can create such tags with a repository ruleset before relying on the refusals.

### Recording reviews

`docs/release-reviews.json` records completed reviews. Until the file exists, every review counts as incomplete. It needs one entry for each review skill in `.agents/skills`:

```json
{
  "review-mathematics": {
    "reviewer": "name",
    "evidence": "link to the review",
    "open_findings": 0,
    "book": "output of: git rev-parse HEAD:book",
    "lean": "output of: git rev-parse HEAD:lean"
  }
}
```

`book` and `lean` are the Git trees that were reviewed. Any later change to either directory makes the review out of date. The script checks that the record is complete and current. It cannot judge whether a review was sound.

## Building locally

The command builds the release files from one committed tree on your machine. Install Python 3.9 or later, Git, Tectonic 0.17.0 (the version CI uses; the script records the version but does not enforce it), and Elan, which selects the Lean toolchain named in the snapshot. Tectonic may need network access for uncached TeX bundle files, Elan for the toolchain, and Lake for dependencies.

From the repository root, choose a new output directory:

```sh
python3 scripts/preview-release.py 0.1.0 /tmp/atg-preview --ref HEAD
```

The version must be `0.x.y` with nonnegative integer components and no leading zeroes. Add `--release` to try 1.0.0 or later under the rules above. `--ref` defaults to `HEAD`. The command resolves the ref to a commit, creates a Git source archive, and builds the PDF and Lean audit from an isolated extraction of that archive. Uncommitted and untracked files are not part of the build. Links to the review skills stay in the archive but are left out of the extraction. Any other symbolic link is refused, because leaving out a linked source file would skip its checks. The preview script itself is the copy you run, so commit changes to it before relying on a result. The snapshot must contain the book build and audit scripts.

The destination must not already exist; its parent is created if needed. Builds use a temporary directory beside the destination, which is removed when a build fails or is interrupted with Ctrl-C. A killed process can leave a `.atg-preview-*` directory there. A completed output directory appears only after all checks pass, and existing files are never overwritten. When a step fails, the last 30 lines of its log are printed and the full log is discarded with the temporary directory.

If `lean/lake-manifest.json` lists a package named `mathlib`, the command runs `lake exe cache get` before the Lean audit. This downloads dependencies and compiled Mathlib files and needs several gigabytes of free space beside the destination.

## Output

- `atg-VERSION-source.tar`: every file tracked at the commit, under `atg-VERSION-source/`.
- `atg-VERSION.pdf`: the manuscript PDF.
- `PENDING.txt`: the draft notices recovered from the LaTeX log, and the incomplete reviews.
- `book-build.log`, `latex.log`, `lean-audit.log`, `mathlib-cache.log` when Mathlib is used, and `correspondence.log` for 1.0.0 and later. They are not attached to a release. Logs can contain local paths, so read them before sharing.
- `manifest.json`: commit, version, Lean toolchain, Lake dependency manifest, Tectonic bundle URL and redirect target, tool versions, checksums, the checks that ran, pending items and incomplete reviews.

The LaTeX and Lean sources are distributed as one archive. The book build, the Lean audit and the correspondence check refer to each other's files, so one archive from one commit keeps them matching and can be built as extracted. Separate archives would not build on their own. External dependencies are not included; the manifest records the Lean toolchain and Lake dependency revisions. The manuscript pins Tectonic's v33 bundle at `https://relay.fullyjustified.net/default_bundle_v33.tar`, which redirects to `https://data1.fullyjustified.net/tlextras-2022.0r0.tar`. The manifest reads both URLs from `scripts/build-book.sh`. It does not calculate a separate bundle digest. The archive's checksum may differ between Git versions.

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

## What the build does not do

- The build creates no tag, GitHub release or upload.
- It does not check sources, licenses or changes since the last release, and it does not judge the reviews. A successful run does not establish mathematical correspondence.
- It does not stamp the version or a draft label into the PDF.
- Only the publishing step checks that a tag is on `main`.
