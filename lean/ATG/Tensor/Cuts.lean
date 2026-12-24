import ATG.Tensor.LocalMaps
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Cuts and rank

The first section of chapter 3, for a network on any finite multigraph:

1. A flattening collects the output labels of the sites in `S` into a row index and
   those of the other sites into a column index.
2. Every wire crosses the cut, or lies inside `S`, or lies outside `S`. Fix the values
   `a` on the crossing wires. The sums over the other two kinds of wire are then
   independent, so the flattening is `Σ_a L_a R_aᵀ`. Its rank is at most the number of
   choices of `a`, which is the crossing product.
3. The flattening of a shared label contains a `q × q` identity matrix. Every cut with
   sites on both sides therefore satisfies `q ≤ D_S`.
4. Local maps multiply a flattening on the left and on the right, so they cannot raise
   its rank.

Wire values and output labels may be any finite types. The dimension of a wire is the
number of its values.

## Sources

Some definitions and proofs are adapted from openai/math (Apache-2.0) at revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in `lean/OAI/LinearAlgebra/SpectralBooks/`. The
license text is in `lean/licenses/openai-math-LICENSE`.

* `SiteFlattening.lean`: `flattening` is `Crossing.cutMatrix`, with the cut given by a
  `Finset`. `flattening_localMatrices` is `cutMatrix_factor_of_restriction`, with the two
  outer matrices named and the second one transposed, as in the text.
* `PortNetwork.lean`: `Multigraph` and `network` follow `PortGraph` and
  `PortGraph.contraction`. Loops are excluded here, so a site sees each of its wires once
  and needs no separate ports.

The proof of the general cut bound follows the manuscript. Upstream bounds the rank of a
sum of basis tensors (`cutMatrix_rank_basisTensor_le` in `WireCutRank.lean`), not of a
network with arbitrary arrays.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.Cuts

/-! ## Flattenings -/

section Flattening

variable {V : Type*} [DecidableEq V] {K : Type*} {O : V → Type*}

/-- Put together output labels for the sites in `S` and for the other sites. -/
def joinLabels (S : Finset V) (r : ∀ v : {v // v ∈ S}, O v) (c : ∀ v : {v // v ∉ S}, O v) :
    ∀ v, O v :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) O).symm (r, c)

theorem joinLabels_mem (S : Finset V) (r : ∀ v : {v // v ∈ S}, O v)
    (c : ∀ v : {v // v ∉ S}, O v) (v : {v // v ∈ S}) : joinLabels S r c v = r v := by
  simp [joinLabels, Equiv.piEquivPiSubtypeProd_symm_apply, v.property]

theorem joinLabels_notMem (S : Finset V) (r : ∀ v : {v // v ∈ S}, O v)
    (c : ∀ v : {v // v ∉ S}, O v) (v : {v // v ∉ S}) : joinLabels S r c v = c v := by
  simp [joinLabels, Equiv.piEquivPiSubtypeProd_symm_apply, v.property]

/-- The `S`-flattening of a tensor given by its coefficients. Rows are indexed by the
output labels in `S` and columns by those outside `S`. -/
def flattening (S : Finset V) (T : (∀ v, O v) → K) :
    Matrix (∀ v : {v // v ∈ S}, O v) (∀ v : {v // v ∉ S}, O v) K :=
  fun r c => T (joinLabels S r c)

variable [Fintype V] [Field K] [∀ v, Fintype (O v)]

/-- The cut rank of `T` at `S`. -/
noncomputable def cutRank (S : Finset V) (T : (∀ v, O v) → K) : ℕ :=
  (flattening S T).rank

end Flattening

/-! ## Networks on a multigraph -/

section Network

/-- A multigraph without loops. Each wire is given a tail and a head, but the direction
plays no role in the contraction. Parallel wires are different members of `E`. -/
structure Multigraph (V E : Type*) where
  tail : E → V
  head : E → V
  no_loops : ∀ e, tail e ≠ head e

variable {V E : Type*} (G : Multigraph V E)

/-- The wire `e` meets the site `v`. -/
def Multigraph.Meets (v : V) (e : E) : Prop := G.tail e = v ∨ G.head e = v

/-- The wire `e` has exactly one end in `S`. -/
def Multigraph.Crosses (S : Finset V) (e : E) : Prop := ¬(G.tail e ∈ S ↔ G.head e ∈ S)

instance [DecidableEq V] (S : Finset V) : DecidablePred (G.Crosses S) :=
  fun _ => inferInstanceAs (Decidable (¬_))

variable {K : Type*} [Field K] {O : V → Type*} {X : E → Type*}

instance [DecidableEq V] (v : V) : DecidablePred (G.Meets v) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The arrays of a network: at each site, one entry for every output label and every
choice of values on the wires that meet the site. -/
abbrev Arrays (K : Type*) (O : V → Type*) (X : E → Type*) : Type _ :=
  ∀ v, O v → (∀ e : {e // G.Meets v e}, X e) → K

/-- The contraction of a network: multiply the entries at all sites and sum over the
values of all wires. -/
def network [Fintype V] [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)]
    (t : Arrays G K O X) : (∀ v, O v) → K :=
  fun i => ∑ x : ∀ e, X e, ∏ v, t v (i v) (fun e => x e)

/-- The crossing product `D_S`: the product of the dimensions of the crossing wires. -/
def crossingProduct [Fintype E] [DecidableEq V] (X : E → Type*) [∀ e, Fintype (X e)]
    (S : Finset V) : ℕ :=
  ∏ e with G.Crosses S e, Fintype.card (X e)

end Network

/-! ## The cut bound -/

section CutBound

variable {V E : Type*} [DecidableEq V] (G : Multigraph V E) (S : Finset V)
  {K : Type*} [Field K] {O : V → Type*} {X : E → Type*}

/-- Values on the wires that cross the cut. -/
abbrev CrossingValues (X : E → Type*) := ∀ e : {e // G.Crosses S e}, X e

/-- Values on the wires with both ends in `S`. -/
abbrev InnerValues (X : E → Type*) := ∀ e : {e // G.tail e ∈ S ∧ G.head e ∈ S}, X e

/-- Values on the wires with both ends outside `S`. -/
abbrev OuterValues (X : E → Type*) := ∀ e : {e // G.tail e ∉ S ∧ G.head e ∉ S}, X e

variable {G S}

omit [DecidableEq V] in
theorem inner_of_not_crosses {v : V} (hv : v ∈ S) {e : E} (he : G.Meets v e)
    (hc : ¬G.Crosses S e) : G.tail e ∈ S ∧ G.head e ∈ S := by
  have same := not_not.mp hc
  rcases he with rfl | rfl
  · exact ⟨hv, same.mp hv⟩
  · exact ⟨same.mpr hv, hv⟩

omit [DecidableEq V] in
theorem outer_of_not_crosses {v : V} (hv : v ∉ S) {e : E} (he : G.Meets v e)
    (hc : ¬G.Crosses S e) : G.tail e ∉ S ∧ G.head e ∉ S := by
  have same := not_not.mp hc
  rcases he with rfl | rfl
  · exact ⟨hv, fun h => hv (same.mpr h)⟩
  · exact ⟨fun h => hv (same.mp h), hv⟩

/-- What a site in `S` sees: only crossing wires and wires inside `S`. -/
def seenInside (a : CrossingValues G S X) (g : InnerValues G S X) {v : V} (hv : v ∈ S) :
    ∀ e : {e // G.Meets v e}, X e :=
  fun e => if hc : G.Crosses S e then a ⟨e, hc⟩ else g ⟨e, inner_of_not_crosses hv e.2 hc⟩

/-- What a site outside `S` sees: only crossing wires and wires outside `S`. -/
def seenOutside (a : CrossingValues G S X) (h : OuterValues G S X) {v : V} (hv : v ∉ S) :
    ∀ e : {e // G.Meets v e}, X e :=
  fun e => if hc : G.Crosses S e then a ⟨e, hc⟩ else h ⟨e, outer_of_not_crosses hv e.2 hc⟩

variable (G S X)

/-- A choice of values on all wires consists of a choice `a` on the crossing wires, a
choice `g` inside `S` and a choice `h` outside `S`. -/
def splitWires : (∀ e, X e) ≃ CrossingValues G S X × InnerValues G S X × OuterValues G S X where
  toFun x := (fun e => x e, fun e => x e, fun e => x e)
  invFun p e :=
    if hc : G.Crosses S e then p.1 ⟨e, hc⟩
    else if ht : G.tail e ∈ S then p.2.1 ⟨e, ht, (not_not.mp hc).mp ht⟩
    else p.2.2 ⟨e, ht, fun hh => ht ((not_not.mp hc).mpr hh)⟩
  left_inv x := by
    funext e
    dsimp only
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨a, g, h⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e
      exact dite_eq_left e.2
    · funext e
      have hc : ¬G.Crosses S e := not_not.mpr (iff_of_true e.2.1 e.2.2)
      exact (dite_eq_right hc).trans (dite_eq_left e.2.1)
    · funext e
      have hc : ¬G.Crosses S e := not_not.mpr (iff_of_false e.2.1 e.2.2)
      exact (dite_eq_right hc).trans (dite_eq_right e.2.1)

variable {G S X}

theorem split_seenInside (a : CrossingValues G S X) (g : InnerValues G S X)
    (h : OuterValues G S X) {v : V} (hv : v ∈ S) :
    (fun e : {e // G.Meets v e} => (splitWires G S X).symm (a, g, h) e) = seenInside a g hv := by
  funext e
  change (if hc : G.Crosses S e then _ else _) = _
  unfold seenInside
  split_ifs with hc ht
  · rfl
  · rfl
  · exact absurd (inner_of_not_crosses hv e.2 hc).1 ht

theorem split_seenOutside (a : CrossingValues G S X) (g : InnerValues G S X)
    (h : OuterValues G S X) {v : V} (hv : v ∉ S) :
    (fun e : {e // G.Meets v e} => (splitWires G S X).symm (a, g, h) e) = seenOutside a h hv := by
  funext e
  change (if hc : G.Crosses S e then _ else _) = _
  unfold seenOutside
  split_ifs with hc ht
  · rfl
  · exact absurd ht (outer_of_not_crosses hv e.2 hc).1
  · rfl

variable [Fintype V] [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)]

/-- The columns `L_a`: fix the crossing values and sum over the wires inside `S`. -/
def leftFactor (S : Finset V) (t : Arrays G K O X) :
    Matrix (∀ v : {v // v ∈ S}, O v) (CrossingValues G S X) K :=
  fun r a => ∑ g : InnerValues G S X, ∏ v : {v // v ∈ S}, t v (r v) (seenInside a g v.2)

/-- The columns `R_a`: fix the crossing values and sum over the wires outside `S`. -/
def rightFactor (S : Finset V) (t : Arrays G K O X) :
    Matrix (∀ v : {v // v ∉ S}, O v) (CrossingValues G S X) K :=
  fun c a => ∑ h : OuterValues G S X, ∏ v : {v // v ∉ S}, t v (c v) (seenOutside a h v.2)

/-- Sorting the terms by the crossing values gives `M = Σ_a L_a R_aᵀ`. -/
theorem flattening_network (S : Finset V) (t : Arrays G K O X) :
    flattening S (network G t) = leftFactor S t * (rightFactor S t).transpose := by
  ext r c
  rw [Matrix.mul_apply]
  change ∑ x : ∀ e, X e, ∏ v, t v (joinLabels S r c v) (fun e => x e) = _
  rw [← Equiv.sum_comp (splitWires G S X).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Matrix.transpose_apply, leftFactor, rightFactor,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
  congr 1
  · refine Finset.prod_congr (by ext; simp) fun v _ => ?_
    rw [split_seenInside a g h v.2, joinLabels_mem]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [split_seenOutside a g h v.2, joinLabels_notMem]

omit [Fintype V] in
/-- There are `D_S` choices of values on the crossing wires. -/
theorem card_crossingValues (S : Finset V) :
    Fintype.card (CrossingValues G S X) = crossingProduct G X S := by
  rw [Fintype.card_pi, crossingProduct]
  exact (Finset.prod_subtype _ (by simp) fun e => Fintype.card (X e)).symm

variable [∀ v, Fintype (O v)]

/-- **General cut bound.** The cut rank of the contraction of a network is at most the
product of the dimensions of the crossing wires. -/
theorem rank_le_crossing_product (S : Finset V) (t : Arrays G K O X) :
    cutRank S (network G t) ≤ crossingProduct G X S := by
  rw [cutRank, flattening_network, ← card_crossingValues]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end CutBound

/-! ## A shared label -/

section SharedLabel

variable {V : Type*} [DecidableEq V] [Fintype V] {K : Type*} [Field K]

/-- The shared label `Δ_n(q)`, where `n` is the number of sites in `V`. Its coefficient is `1`
if all labels are equal and `0` otherwise. -/
def sharedLabel (V : Type*) [Fintype V] [DecidableEq V] (K : Type*) [Field K] (q : ℕ) :
    (V → Fin q) → K :=
  fun i => if ∀ v w, i v = i w then 1 else 0

/-- Keep the rows and columns in which all labels are equal. This leaves an identity
matrix. -/
theorem flattening_sharedLabel_submatrix (q : ℕ) {S : Finset V} (inside : S.Nonempty)
    (outside : ∃ v, v ∉ S) :
    (flattening S (sharedLabel V K q)).submatrix (fun l _ => l) (fun m _ => m) = 1 := by
  obtain ⟨s, hs⟩ := inside
  obtain ⟨u, hu⟩ := outside
  ext l m
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  refine if_congr ⟨fun equal => ?_, ?_⟩ rfl rfl
  · have := equal s u
    rwa [joinLabels_mem S _ _ ⟨s, hs⟩, joinLabels_notMem S _ _ ⟨u, hu⟩] at this
  · rintro rfl
    have constant : ∀ v, joinLabels (O := fun _ : V => Fin q) S (fun _ => l) (fun _ => l) v = l := by
      intro v
      by_cases hv : v ∈ S
      · exact joinLabels_mem (O := fun _ : V => Fin q) S _ _ ⟨v, hv⟩
      · exact joinLabels_notMem (O := fun _ : V => Fin q) S _ _ ⟨v, hv⟩
    exact fun v w => (constant v).trans (constant w).symm

/-- The cut rank of the shared label is at least `q` if both sides contain a site. -/
theorem le_cutRank_sharedLabel (q : ℕ) {S : Finset V} (inside : S.Nonempty)
    (outside : ∃ v, v ∉ S) : q ≤ cutRank S (sharedLabel V K q) := by
  have bound := Matrix.rank_submatrix_le (flattening S (sharedLabel V K q))
    (fun (l : Fin q) _ => l) (fun (m : Fin q) _ => m)
  rwa [flattening_sharedLabel_submatrix q inside outside, Matrix.rank_one, Fintype.card_fin]
    at bound

/-- **Every cut must carry the label.** -/
theorem sharedLabel_le_crossing_product {E : Type*} [Fintype E] [DecidableEq E]
    {G : Multigraph V E} {X : E → Type*} [∀ e, Fintype (X e)] {q : ℕ}
    (t : Arrays G K (fun _ => Fin q) X) (h : network G t = sharedLabel V K q)
    {S : Finset V} (inside : S.Nonempty) (outside : ∃ v, v ∉ S) :
    q ≤ crossingProduct G X S :=
  (h ▸ le_cutRank_sharedLabel q inside outside).trans (rank_le_crossing_product S t)

end SharedLabel

/-! ## Local maps -/

section LocalMaps

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

section Matrices

variable {O O' : V → Type*} [∀ v, Fintype (O v)]

/-- The product of the local matrices at the sites selected by `p`. -/
def productMatrix (p : V → Prop) [DecidablePred p] (A : ∀ v, Matrix (O' v) (O v) K) :
    Matrix (∀ v : {v // p v}, O' v) (∀ v : {v // p v}, O v) K :=
  fun r a => ∏ v : {v // p v}, A v (r v) (a v)

/-- Splitting the product of local entries at the cut gives `M' = A_S M A_{V∖S}ᵀ`. -/
theorem flattening_localMatrices (S : Finset V) (A : ∀ v, Matrix (O' v) (O v) K)
    (T : (∀ v, O v) → K) (T' : (∀ v, O' v) → K)
    (h : ∀ i', T' i' = ∑ i, (∏ v, A v (i' v) (i v)) * T i) :
    flattening S T' = productMatrix (· ∈ S) A * flattening S T *
      (productMatrix (· ∉ S) A).transpose := by
  ext r c
  change T' (joinLabels S r c) = _
  rw [h, ← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ S) O).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
  rw [show (Equiv.piEquivPiSubtypeProd (· ∈ S) O).symm (a, b) = joinLabels S a b from rfl]
  simp only [joinLabels_mem, joinLabels_notMem, productMatrix, flattening]
  ring

end Matrices

variable {H H' : V → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)]
  [∀ v, AddCommGroup (H' v)] [∀ v, Module K (H' v)]
  {O O' : V → Type*} [∀ v, Fintype (O v)] [∀ v, DecidableEq (O v)]
  [∀ v, Fintype (O' v)] [∀ v, DecidableEq (O' v)]

/-- The coefficients of a tensor in the basis of simple tensors that comes from a basis at
each site. -/
noncomputable def coefficients (b : ∀ v, Module.Basis (O v) K (H v)) (T : ⨂[K] v, H v) :
    (∀ v, O v) → K :=
  fun i => (Basis.piTensorProduct b).repr T i

omit [∀ v, DecidableEq (O' v)] in
/-- The coefficients of `(⨂ A_v) T`. On a simple tensor this is the rule for product maps,
and both sides are linear. -/
theorem coefficients_map (b : ∀ v, Module.Basis (O v) K (H v))
    (b' : ∀ v, Module.Basis (O' v) K (H' v)) (A : ∀ v, H v →ₗ[K] H' v) (T : ⨂[K] v, H v)
    (i' : ∀ v, O' v) :
    coefficients b' (PiTensorProduct.map A T) i' =
      ∑ i, (∏ v, LinearMap.toMatrix (b v) (b' v) (A v) (i' v) (i v)) * coefficients b T i := by
  conv_lhs => rw [← (Basis.piTensorProduct b).sum_repr T]
  simp only [coefficients, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply, LinearMap.toMatrix_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [∀ v, DecidableEq (O' v)] in
/-- The rank of a product is at most the rank of each factor. -/
theorem rank_map_le (S : Finset V) (b : ∀ v, Module.Basis (O v) K (H v))
    (b' : ∀ v, Module.Basis (O' v) K (H' v)) (A : ∀ v, H v →ₗ[K] H' v) (T : ⨂[K] v, H v) :
    cutRank S (coefficients b' (PiTensorProduct.map A T)) ≤ cutRank S (coefficients b T) := by
  rw [cutRank, flattening_localMatrices S _ _ _ (coefficients_map b b' A T)]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The cut rank does not depend on the bases. This is `rank_map_le` for identity maps. -/
theorem cutRank_basis_independent (S : Finset V) {O'' : V → Type*} [∀ v, Fintype (O'' v)]
    [∀ v, DecidableEq (O'' v)] (b : ∀ v, Module.Basis (O v) K (H v))
    (c : ∀ v, Module.Basis (O'' v) K (H v)) (T : ⨂[K] v, H v) :
    cutRank S (coefficients b T) = cutRank S (coefficients c T) := by
  apply le_antisymm
  · simpa using rank_map_le S c b (fun _ => LinearMap.id) T
  · simpa using rank_map_le S b c (fun _ => LinearMap.id) T

omit [Fintype V] [DecidableEq V] in
/-- If all local maps are bijective, some local maps send the new tensor back. -/
theorem exists_inverse_maps (A : ∀ v, H v →ₗ[K] H' v) (bijective : ∀ v, Function.Bijective (A v)) :
    ∃ B : ∀ v, H' v →ₗ[K] H v, ∀ T : ⨂[K] v, H v,
      PiTensorProduct.map B (PiTensorProduct.map A T) = T := by
  refine ⟨fun v => (LinearEquiv.ofBijective (A v) (bijective v)).symm.toLinearMap, fun T => ?_⟩
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have identity : (fun v => (LinearEquiv.ofBijective (A v) (bijective v)).symm.toLinearMap ∘ₗ
      A v) = fun _ => LinearMap.id := by
    funext v
    ext x
    exact (LinearEquiv.ofBijective (A v) (bijective v)).symm_apply_apply x
  rw [identity, PiTensorProduct.map_id, LinearMap.id_apply]

/-- **Local maps do not raise cut rank.** If all of them are invertible, the original tensor
is recovered by the inverse maps, and the two ranks are equal. -/
theorem rank_restriction_le (S : Finset V) (b : ∀ v, Module.Basis (O v) K (H v))
    (b' : ∀ v, Module.Basis (O' v) K (H' v)) (A : ∀ v, H v →ₗ[K] H' v) (T : ⨂[K] v, H v) :
    cutRank S (coefficients b' (PiTensorProduct.map A T)) ≤ cutRank S (coefficients b T) ∧
      ((∀ v, Function.Bijective (A v)) →
        cutRank S (coefficients b' (PiTensorProduct.map A T)) = cutRank S (coefficients b T)) := by
  refine ⟨rank_map_le S b b' A T, fun bijective => le_antisymm (rank_map_le S b b' A T) ?_⟩
  obtain ⟨B, recover⟩ := exists_inverse_maps A bijective
  have back := rank_map_le S b' b B (PiTensorProduct.map A T)
  rwa [recover] at back

end LocalMaps

end ATG.Tensor.Cuts
