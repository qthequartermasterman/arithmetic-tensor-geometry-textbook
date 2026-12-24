# Chapter 3 integration and source notes

Issue #31; based on `origin/main` at 7e164c9. Chapter 2 is proposed in PR #32,
not included in this branch. On integration place `cuts-and-rank` after
`tensors-local-maps` and its solutions after `tensors-local-maps-solutions`
in `book/main.tex`; resolve that shared-file conflict without dropping either
include. The standalone draft currently numbers this as chapter 2. The
interface assumes finite tensor products with pure-tensor bases, factorwise
local maps and evaluation on oriented dual wire factors. PR #32's objects
`def:ch2-restriction` and `thm:ch2-contraction-basis` provide those conventions;
their general formalization is pending under #30. Recheck these dependencies
and the order after integration.

The cut argument is independently arranged from the finite-sum method of the
existing triangle chapter; the latter's `ATG.Tensor.ExactNetwork` only treats
three sites and does not establish the general theorem. Chapter 3's new names
are provisional and every new object and solution is visibly pending #31. The
build generates the scoped registry entries from the source; no general-network
Lean proof is claimed.

For the optional application, Dür, Vidal and Cirac, *Three qubits can be
entangled in two inequivalent ways*, arXiv:quant-ph/0005115v2 (8 June 2000),
Sections II–III, gives the physical classification and the GHZ and W states:
<https://arxiv.org/pdf/quant-ph/0005115v2>. The manuscript uses unnormalized
representatives and proves only their algebraic incomparability under local
linear maps, not the paper's complete SLOCC classification. The calculation is
written independently; no third-party text or figures are incorporated.
