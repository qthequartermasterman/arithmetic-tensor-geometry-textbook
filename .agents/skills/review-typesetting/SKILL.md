---
name: review-typesetting
description: Review textbook pull requests for typesetting and print/digital accessibility, including broken references, grayscale figures, and awkward page breaks.
---

# Typesetting and accessibility

Read `docs/project-specification.md` and `book/AGENTS.md`. Use the CI LaTeX PDF
and logs for the reviewed revision when available. Inspect changed pages and
their neighbors; if only source is available, mark visual findings as
unverified rather than reporting them as observed.

1. Follow changed cross-references, citations, and links to their targets.
   Check for unresolved markers in the PDF and relevant CI diagnostics.
   Check that printed IDs and declaration names are visible and legible.
2. Inspect figures in grayscale for contrast and whether labels, patterns, or
   shapes carry the same information as color. Check readable labels, useful
   captions, and a textual explanation where necessary for digital reading.
3. Check for orphaned headings, splits that disconnect statements or exercises
   from their context, clipped or overfull content, and detached captions.
   Propose a local layout change and identify pages to recheck after it.

For each finding report **stable ID or file:line (plus PDF page if available) |
severity | kind | evidence | proposed remedy**. Use `blocker` for unreadable
essential content or a build failure, `major` for lost information or a broken
reference, and `minor` for local layout polish. Distinguish visual defects and
layout judgments from build failures: report the latter only with a failing
CI job or command and diagnostic, even if a PDF was still produced. Note
unavailable artifacts and scope limits. Do not edit the PR.
