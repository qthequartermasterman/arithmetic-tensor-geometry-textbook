import ATG.Tensor.Cuts
import ATG.Tensor.PriceSystems.SpectralPoints
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Flattening ranks are spectral points

1. A matrix of rank `r` is a product `P Q` through a space of dimension `r`, where `P` has a
   left inverse and `Q` a right inverse. Taking Kronecker products of these matrices shows that
   the rank of `M ⊗ N` is the product of the ranks.
2. `Restricts`, the restriction in coordinates, is the restriction by local maps of chapter 2,
   and the flattening at `A` has the cut rank of chapter 3. So the theorem of chapter 3 says
   that restriction does not raise the flattening rank.
3. The flattening of a direct sum has two diagonal blocks and zero columns, so the ranks add.
   The flattening of a product grouped by site is a Kronecker product, so the ranks multiply.
4. Renaming the sites gives the same results at `B` and `C`.

## Sources

`rank_fromBlocks_diagonal` is copied from
`OAI.LinearAlgebra.SpectralBooks.rank_fromBlocks_diagonal`, in
`lean/OAI/LinearAlgebra/SpectralBooks/BlockDiagRank.lean` of openai/math (Apache-2.0) at
revision `25d68c071b4859f800ddbe07a3d51f37830104d2`. Only the names of the variables and the
layout were changed. The license text is in `lean/licenses/openai-math-LICENSE`.

Upstream proves the same theorem for any cut of any number of sites, as
`SiteTensor.cutSpectrum` in `CutSpectrum.lean`. Its proof that a Kronecker product multiplies
ranks uses tensor products of the column spaces. The proof here follows the manuscript.
-/

open scoped BigOperators Kronecker TensorProduct

namespace ATG.Tensor.PriceSystems

open ATG.Tensor.ExactNetwork
open ATG.Tensor.ManyCopies (siteProduct)

/-! ## The rank of a Kronecker product -/

section Kronecker

variable {K : Type} [Field K]

/-- A matrix of rank `r` is `P * Q`, where `P` has `r` columns and a left inverse, and `Q` has
`r` rows and a right inverse. The columns of `P` are a basis of the column space of `M`, and `Q`
records how each column of `M` is made from them. -/
theorem exists_rank_factorization {R C : Type} [Fintype R] [DecidableEq R] [Fintype C]
    [DecidableEq C] (M : Matrix R C K) {r : ℕ} (hr : M.rank = r) :
    ∃ (P : Matrix R (Fin r) K) (Q : Matrix (Fin r) C K)
      (L : Matrix (Fin r) R K) (R' : Matrix C (Fin r) K),
      M = P * Q ∧ L * P = 1 ∧ Q * R' = 1 := by
  let b : Module.Basis (Fin r) K (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ hr
  let P : Matrix R (Fin r) K := fun i s => (b s : R → K) i
  let column (j : C) : LinearMap.range M.mulVecLin := ⟨M.col j, Pi.single j 1, by simp⟩
  let Q : Matrix (Fin r) C K := fun s j => b.repr (column j) s
  have product : M = P * Q := by
    ext i j
    calc M i j = ((∑ s, b.repr (column j) s • b s : LinearMap.range M.mulVecLin) : R → K) i := by
          rw [b.sum_repr]
          rfl
      _ = ∑ s, P i s * Q s j := by
          rw [Submodule.coe_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ = (P * Q) i j := (Matrix.mul_apply ..).symm
  have rankP : r ≤ P.rank :=
    (hr.symm.trans (congrArg Matrix.rank product)).trans_le (Matrix.rank_mul_le_left _ _)
  have rankQ : r ≤ Q.rank :=
    (hr.symm.trans (congrArg Matrix.rank product)).trans_le (Matrix.rank_mul_le_right _ _)
  -- The columns of `P` are independent, so `P` has a left inverse.
  have injective : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := P.mulVecLin.finrank_range_add_finrank_ker
    have : Module.finrank K (LinearMap.range P.mulVecLin) = P.rank := rfl
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at *
    omega
  -- The rows of `Q` are independent, so `Q` has a right inverse.
  have surjective : Function.Surjective Q.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    exact (Module.finrank_fin_fun K).trans_le rankQ
  obtain ⟨l, hl⟩ := P.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  obtain ⟨s, hs⟩ := Q.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surjective)
  refine ⟨P, Q, LinearMap.toMatrix' l, LinearMap.toMatrix' s, product, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hs

/-- **Rank of a Kronecker product.** With `M = P Q` and `N = P' Q'`, the product
`(P ⊗ P') (Q ⊗ Q')` bounds the rank from above, and the inverses on both sides turn `M ⊗ N` into
an identity matrix. -/
theorem rank_kronecker {R C R' C' : Type} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (M : Matrix R C K) (N : Matrix R' C' K) : (M ⊗ₖ N).rank = M.rank * N.rank := by
  classical
  generalize hr : M.rank = r
  generalize hr' : N.rank = r'
  obtain ⟨P, Q, L, S, hM, hL, hS⟩ := exists_rank_factorization M hr
  obtain ⟨P', Q', L', S', hN, hL', hS'⟩ := exists_rank_factorization N hr'
  have factor : M ⊗ₖ N = (P ⊗ₖ P') * (Q ⊗ₖ Q') := by
    rw [hM, hN, Matrix.mul_kronecker_mul]
  have identity : (L ⊗ₖ L') * (M ⊗ₖ N) * (S ⊗ₖ S') = 1 := by
    have left : (L ⊗ₖ L') * (P ⊗ₖ P') = 1 := by
      rw [← Matrix.mul_kronecker_mul, hL, hL', Matrix.one_kronecker_one]
    rw [factor, ← Matrix.mul_assoc, left, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hS, hS',
      Matrix.one_kronecker_one]
  apply le_antisymm
  · rw [factor]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
    simp
  · calc r * r' = (1 : Matrix (Fin r × Fin r') (Fin r × Fin r') K).rank := by
          rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (M ⊗ₖ N).rank := by
          rw [← identity]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Kronecker

/-! ## The restriction and the cut ranks of chapters 2 and 3 -/

section Coordinates

/-- The label sets of the three sites, as a family over the sites `0`, `1`, `2`. -/
def labels (A B C : Type) : Fin 3 → Type
  | 0 => A
  | 1 => B
  | 2 => C

instance {A B C : Type} [Fintype A] [Fintype B] [Fintype C] : ∀ v, Fintype (labels A B C v)
  | 0 => inferInstanceAs (Fintype A)
  | 1 => inferInstanceAs (Fintype B)
  | 2 => inferInstanceAs (Fintype C)

instance {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    ∀ v, DecidableEq (labels A B C v)
  | 0 => inferInstanceAs (DecidableEq A)
  | 1 => inferInstanceAs (DecidableEq B)
  | 2 => inferInstanceAs (DecidableEq C)

/-- One label at each site. -/
def allLabels {A B C : Type} (i : A) (j : B) (k : C) : ∀ v, labels A B C v
  | 0 => i
  | 1 => j
  | 2 => k

variable {K : Type} [Field K] {A B C A' B' C' : Type}

/-- The coefficients of a three-site tensor, as a function of all labels together. -/
def family (T : A → B → C → K) : (∀ v, labels A B C v) → K := fun i => T (i 0) (i 1) (i 2)

theorem allLabels_eta (i : ∀ v, labels A B C v) : allLabels (i 0) (i 1) (i 2) = i := by
  funext v
  fin_cases v <;> rfl

/-- Summing over all labels together is summing over the three sites in turn. -/
theorem sum_labels [Fintype A] [Fintype B] [Fintype C] (f : (∀ v, labels A B C v) → K) :
    ∑ i, f i = ∑ i, ∑ j, ∑ k, f (allLabels i j k) := by
  let e : A × B × C ≃ (∀ v, labels A B C v) :=
    { toFun := fun p => allLabels p.1 p.2.1 p.2.2
      invFun := fun i => (i 0, i 1, i 2)
      left_inv := fun _ => rfl
      right_inv := allLabels_eta }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

variable [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']

omit [Fintype A] [Fintype B] [Fintype C] in
/-- The formula in the definition of `Restricts`, for a family of three matrices. -/
theorem family_restricts (S : A → B → C → K) (T : A' → B' → C' → K)
    (M : ∀ v, Matrix (labels A B C v) (labels A' B' C' v) K) :
    (∀ i, family S i = ∑ i', (∏ v, M v (i v) (i' v)) * family T i') ↔
      ∀ i j k, S i j k = ∑ i', ∑ j', ∑ k', M 0 i i' * M 1 j j' * M 2 k k' * T i' j' k' := by
  simp only [sum_labels, Fin.prod_univ_three]
  exact ⟨fun h i j k => h (allLabels i j k), fun h i => h (i 0) (i 1) (i 2)⟩

section Tensors

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq A'] [DecidableEq B']
  [DecidableEq C']

/-- The element of the tensor product with the given coefficients in the standard bases. -/
noncomputable def toTensor (T : A → B → C → K) : ⨂[K] v, (labels A B C v → K) :=
  (Basis.piTensorProduct fun v => Pi.basisFun K (labels A B C v)).equivFun.symm (family T)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem coefficients_toTensor (T : A → B → C → K) :
    Cuts.coefficients (fun v => Pi.basisFun K (labels A B C v)) (toTensor T) = family T :=
  (Basis.piTensorProduct fun v => Pi.basisFun K (labels A B C v)).equivFun.apply_symm_apply _

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- `S ≤ T` is the restriction by local maps of chapter 2, written in coordinates. -/
theorem restricts_iff_restriction (S : A → B → C → K) (T : A' → B' → C' → K) :
    Restricts S T ↔ LocalMaps.restriction (toTensor S) (toTensor T) := by
  let b (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (v : Fin 3) :=
    Pi.basisFun K (labels A B C v)
  have same : ∀ X : ⨂[K] v, (labels A B C v → K),
      toTensor S = X ↔ ∀ i, family S i = Cuts.coefficients (b A B C) X i := by
    intro X
    rw [← (Basis.piTensorProduct (b A B C)).equivFun.injective.eq_iff, funext_iff]
    exact forall_congr' fun i => by rw [← coefficients_toTensor]; rfl
  constructor
  · rintro ⟨P, Q, R, h⟩
    let M : ∀ v, Matrix (labels A B C v) (labels A' B' C' v) K
      | 0 => P
      | 1 => Q
      | 2 => R
    refine ⟨fun v => Matrix.toLin (b A' B' C' v) (b A B C v) (M v), (same _).mpr fun i => ?_⟩
    rw [Cuts.coefficients_map (b A' B' C') (b A B C), coefficients_toTensor]
    simp only [LinearMap.toMatrix_toLin]
    exact (family_restricts S T M).mpr h i
  · rintro ⟨f, h⟩
    refine ⟨LinearMap.toMatrix (b A' B' C' 0) (b A B C 0) (f 0),
      LinearMap.toMatrix (b A' B' C' 1) (b A B C 1) (f 1),
      LinearMap.toMatrix (b A' B' C' 2) (b A B C 2) (f 2),
      (family_restricts S T fun v => LinearMap.toMatrix (b A' B' C' v) (b A B C v) (f v)).mp
        fun i => ?_⟩
    rw [(same _).mp h i, Cuts.coefficients_map (b A' B' C') (b A B C), coefficients_toTensor]

end Tensors

/-- The flattening at `A` of chapter 1 has the cut rank of chapter 3 at the first site. -/
theorem cutRank_family (T : A → B → C → K) :
    Cuts.cutRank {0} (family T) = (flattenA T).rank := by
  let row : A → ∀ v : {v : Fin 3 // v ∈ ({0} : Finset (Fin 3))}, labels A B C v := fun i v =>
    match v with
    | ⟨0, _⟩ => i
    | ⟨1, h⟩ => absurd h (by decide)
    | ⟨2, h⟩ => absurd h (by decide)
  let column : B × C → ∀ v : {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}, labels A B C v :=
    fun p v => match v with
    | ⟨0, h⟩ => absurd (by decide) h
    | ⟨1, _⟩ => p.1
    | ⟨2, _⟩ => p.2
  apply le_antisymm
  · have : Cuts.flattening {0} (family T) =
        (flattenA T).submatrix (fun r => r ⟨0, by decide⟩)
          (fun c => (c ⟨1, by decide⟩, c ⟨2, by decide⟩)) := by
      ext r c
      change T _ _ _ = T _ _ _
      rw [Cuts.joinLabels_mem {0} r c ⟨0, by decide⟩, Cuts.joinLabels_notMem {0} r c ⟨1, by decide⟩,
        Cuts.joinLabels_notMem {0} r c ⟨2, by decide⟩]
    rw [Cuts.cutRank, this]
    exact Matrix.rank_submatrix_le _ _ _
  · have : flattenA T = (Cuts.flattening {0} (family T)).submatrix row column := by
      ext i p
      change T _ _ _ = T _ _ _
      rw [Cuts.joinLabels_mem {0} _ _ ⟨0, by decide⟩, Cuts.joinLabels_notMem {0} _ _ ⟨1, by decide⟩,
        Cuts.joinLabels_notMem {0} _ _ ⟨2, by decide⟩]
    rw [this]
    exact Matrix.rank_submatrix_le _ _ _

/-- Local maps do not raise the flattening rank at `A`. This is the theorem of chapter 3. -/
theorem rank_flattenA_mono {S : A → B → C → K} {T : A' → B' → C' → K} (h : Restricts S T) :
    (flattenA S).rank ≤ (flattenA T).rank := by
  classical
  obtain ⟨f, h⟩ := (restricts_iff_restriction S T).mp h
  have bound := (Cuts.rank_restriction_le {0} (fun v => Pi.basisFun K (labels A' B' C' v))
    (fun v => Pi.basisFun K (labels A B C v)) f (toTensor T)).1
  rwa [← h, coefficients_toTensor, coefficients_toTensor, cutRank_family, cutRank_family] at bound

end Coordinates

/-! ## Direct sums and products -/

section Rank

variable {K : Type} [Field K]

/-- The rank of a matrix with two diagonal blocks is the sum of the ranks of the blocks. -/
theorem rank_fromBlocks_diagonal {R C R' C' : Type} [Fintype C] [Fintype C']
    (M : Matrix R C K) (N : Matrix R' C' K) :
    (Matrix.fromBlocks M 0 0 N).rank = M.rank + N.rank := by
  let rows := LinearEquiv.sumArrowLequivProdArrow R R' K K
  let columns := LinearEquiv.sumArrowLequivProdArrow C C' K K
  have blocks : (Matrix.fromBlocks M 0 0 N).mulVecLin =
      rows.symm.toLinearMap ∘ₗ (M.mulVecLin.prodMap N.mulVecLin) ∘ₗ columns.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, rows, columns] <;> rfl
  rw [Matrix.rank, blocks, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

variable {A B C A' B' C' : Type} [Fintype B] [Fintype C] [Fintype B'] [Fintype C']

/-- Order the columns of the flattening with the pairs from `S` first, then the pairs from `T`.
These two groups give the diagonal blocks. All mixed columns are zero. -/
theorem rank_flattenA_directSum (S : A → B → C → K) (T : A' → B' → C' → K) :
    (flattenA (directSum S T)).rank = (flattenA S).rank + (flattenA T).rank := by
  classical
  let pure : (B × C) ⊕ (B' × C') → (B ⊕ B') × (C ⊕ C') :=
    Sum.elim (fun p => (.inl p.1, .inl p.2)) (fun p => (.inr p.1, .inr p.2))
  have blocks : (flattenA (directSum S T)).submatrix id pure =
      Matrix.fromBlocks (flattenA S) 0 0 (flattenA T) := by
    ext (i | i) (p | p) <;> rfl
  -- The mixed columns are zero, so the pure columns recover the whole matrix.
  let recover : Matrix ((B × C) ⊕ (B' × C')) ((B ⊕ B') × (C ⊕ C')) K :=
    fun p s => if pure p = s then 1 else 0
  have factor : flattenA (directSum S T) =
      (flattenA (directSum S T)).submatrix id pure * recover := by
    ext i s
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change _ = (∑ p : B × C, directSum S T i (.inl p.1) (.inl p.2) *
        if ((.inl p.1, .inl p.2) : (B ⊕ B') × (C ⊕ C')) = s then 1 else 0) +
      ∑ p : B' × C', directSum S T i (.inr p.1) (.inr p.2) *
        if ((.inr p.1, .inr p.2) : (B ⊕ B') × (C ⊕ C')) = s then 1 else 0
    rcases i with i | i <;> rcases s with ⟨j | j, k | k⟩ <;>
      simp [flattenA, directSum, Fintype.sum_prod_type, ite_and]
  rw [← rank_fromBlocks_diagonal, ← blocks]
  refine le_antisymm ?_ (Matrix.rank_submatrix_le _ _ _)
  conv_lhs => rw [factor]
  exact Matrix.rank_mul_le_left _ _

/-- After the columns `((j, j'), (k, k'))` are renamed `((j, k), (j', k'))`, the flattening of
`S ⊠ T` is the Kronecker product of the two flattenings. -/
theorem rank_flattenA_siteProduct [Fintype A] [Fintype A'] (S : A → B → C → K)
    (T : A' → B' → C' → K) :
    (flattenA (siteProduct S T)).rank = (flattenA S).rank * (flattenA T).rank := by
  have renamed : flattenA (siteProduct S T) =
      (flattenA S ⊗ₖ flattenA T).submatrix (Equiv.refl _) (Equiv.prodProdProdComm B B' C C') := rfl
  rw [renamed, Matrix.rank_submatrix, rank_kronecker]

end Rank

/-! ## The three spectral points -/

section Points

variable {K : Type} [Field K]

/-- Exchange the sites `A` and `B`. -/
theorem IsSpectralPoint.exchange {F : TensorFunction K} (hF : IsSpectralPoint K F) :
    IsSpectralPoint K fun {A B C} _ _ _ (T : A → B → C → K) => F fun j i k => T i j k where
  nonneg _ := hF.nonneg _
  normalized := by
    rw [← hF.normalized]
    congr 1
    funext i j k
    simp [sharedLabel, Subsingleton.elim i j]
  monotone := by
    rintro A B C A' B' C' _ _ _ _ _ _ S T ⟨P, Q, R, h⟩
    refine hF.monotone ⟨Q, P, R, fun j i k => ?_⟩
    refine (h i j k).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  additive S T := by
    rw [← hF.additive]
    congr 1
    funext i j k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> rfl
  multiplicative S T := hF.multiplicative (fun j i k => S i j k) fun j i k => T i j k

/-- Move the site `C` to the front. -/
theorem IsSpectralPoint.rotate {F : TensorFunction K} (hF : IsSpectralPoint K F) :
    IsSpectralPoint K fun {A B C} _ _ _ (T : A → B → C → K) => F fun k i j => T i j k where
  nonneg _ := hF.nonneg _
  normalized := by
    rw [← hF.normalized]
    congr 1
    funext i j k
    simp [sharedLabel, Subsingleton.elim i j, Subsingleton.elim j k]
  monotone := by
    rintro A B C A' B' C' _ _ _ _ _ _ S T ⟨P, Q, R, h⟩
    refine hF.monotone ⟨R, P, Q, fun k i j => ?_⟩
    refine (h i j k).trans ?_
    calc _ = ∑ i', ∑ k', ∑ j', P i i' * Q j j' * R k k' * T i' j' k' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k', ∑ i', ∑ j', P i i' * Q j j' * R k k' * T i' j' k' := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  additive S T := by
    rw [← hF.additive]
    congr 1
    funext i j k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> rfl
  multiplicative S T := hF.multiplicative (fun k i j => S i j k) fun k i j => T i j k

/-- The flattening rank at `A` satisfies the axioms. -/
theorem isSpectralPoint_rankA :
    IsSpectralPoint K fun {_ _ _} _ _ _ T => ((flattenA T).rank : ℝ) where
  nonneg _ := Nat.cast_nonneg _
  normalized := by rw [rank_flattenA_sharedLabel, Nat.cast_one]
  monotone h := by exact_mod_cast rank_flattenA_mono h
  additive S T := by rw [rank_flattenA_directSum, Nat.cast_add]
  multiplicative S T := by rw [rank_flattenA_siteProduct, Nat.cast_mul]

variable (K) in
/-- **Flattening ranks are spectral points**, at each of the three sites. -/
theorem flattenA_rank_isSpectralPoint :
    (IsSpectralPoint K fun {_ _ _} _ _ _ T => ((flattenA T).rank : ℝ)) ∧
      (IsSpectralPoint K fun {_ _ _} _ _ _ T => ((flattenB T).rank : ℝ)) ∧
      IsSpectralPoint K fun {_ _ _} _ _ _ T => ((flattenC T).rank : ℝ) :=
  ⟨isSpectralPoint_rankA, isSpectralPoint_rankA.exchange, isSpectralPoint_rankA.rotate⟩

end Points

end ATG.Tensor.PriceSystems
