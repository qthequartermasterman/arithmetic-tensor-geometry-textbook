import ATG.Exercises.ChapterThree
import ATG.Tensor.Cuts.GHZW

/-!
# Exercise solutions for chapter 3: GHZ and W

Checked solutions for the exercises of the optional section. The manuscript works over `ℂ`.
The solutions here hold over every field, except where a hypothesis says otherwise.
-/

open scoped BigOperators TensorProduct

namespace ATG.Exercises.ChapterThree

open ATG.Tensor ATG.Tensor.Cuts

/-! ## Tools for three sites with two labels -/

section Tools

variable {K : Type*} [Field K]

/-- A tensor is determined by its coefficients. -/
theorem ext_coefficients {T T' : ⨂[K] _ : Fin 3, (Fin 2 → K)}
    (h : ∀ j, standardCoefficients K T j = standardCoefficients K T' j) : T = T' :=
  (Basis.piTensorProduct fun _ : Fin 3 => Pi.basisFun K (Fin 2)).repr.injective (Finsupp.ext h)

/-- The coefficients of a simple tensor are products of coordinates. -/
theorem coefficients_tprod (u : Fin 3 → Fin 2 → K) (j : Fin 3 → Fin 2) :
    standardCoefficients K (PiTensorProduct.tprod K u) j =
      u 0 (j 0) * u 1 (j 1) * u 2 (j 2) := by
  simp [standardCoefficients, coefficients, Fin.prod_univ_three]

/-- A `2 × 2` matrix has rank one when it is not zero and its determinant is zero. -/
theorem rank_eq_one_iff (M : Matrix (Fin 2) (Fin 2) K) : M.rank = 1 ↔ M ≠ 0 ∧ M.det = 0 := by
  constructor
  · intro h
    refine ⟨fun zero => ?_, by_contra fun det => ?_⟩
    · rw [zero, Matrix.rank_zero] at h
      exact zero_ne_one h
    · have := le_rank_of_det_ne_zero M id id (by simpa using det)
      omega
  · rintro ⟨nonzero, det⟩
    apply le_antisymm
    · by_contra large
      have full : M.rank = 2 :=
        le_antisymm (by simpa using M.rank_le_card_height) (not_le.mp large)
      have onto : LinearMap.range M.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (full.trans (by simp))
      have unit : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp onto)
      exact ((Matrix.isUnit_iff_isUnit_det M).mp unit).ne_zero det
    · obtain ⟨i, j, entry⟩ : ∃ i j, M i j ≠ 0 := by
        by_contra none
        push Not at none
        exact nonzero (Matrix.ext none)
      exact le_rank_of_det_ne_zero M (fun _ : Fin 1 => i) (fun _ => j) (by simpa using entry)

end Tools

/-! ## Slices and scalars -/

section Slices

variable (K : Type*) [Field K]

/-- The slices of `G` at the first site. -/
def sliceG : Fin 2 → Matrix (Fin 2) (Fin 2) K := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]

/-- For `G`, the matrices of rank one in the span of the slices are the nonzero multiples of
each slice. For `W` they are only the nonzero multiples of `B`. -/
theorem exercise11 :
    (∀ i j k, standardCoefficients K (ghz K) ![i, j, k] = sliceG K i j k) ∧
    (∀ x y : K, (x • sliceG K 0 + y • sliceG K 1).det = x * y) ∧
    (∀ x y : K, (x • sliceG K 0 + y • sliceG K 1).rank = 1 ↔ (x ≠ 0 ∧ y = 0) ∨ (x = 0 ∧ y ≠ 0)) ∧
    ∀ x y : K, (x • sliceW K 0 + y • sliceW K 1).rank = 1 ↔ x = 0 ∧ y ≠ 0 := by
  have det : ∀ x y : K, (x • sliceG K 0 + y • sliceG K 1).det = x * y := fun x y => by
    simp [sliceG, Matrix.det_fin_two]
  refine ⟨fun i j k => ?_, det, fun x y => ?_, fun x y => ?_⟩
  · rw [ghz, coefficients_add, coefficients_simpleBasis, coefficients_simpleBasis]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sliceG]
  · rw [rank_eq_one_iff, det]
    have zero : x • sliceG K 0 + y • sliceG K 1 = 0 ↔ x = 0 ∧ y = 0 := by
      rw [← Matrix.ext_iff]
      simp [sliceG, Fin.forall_fin_two]
    rw [Ne, zero, mul_eq_zero]
    tauto
  · rw [rank_eq_one_iff, det_slices]
    have zero : x • sliceW K 0 + y • sliceW K 1 = 0 ↔ x = 0 ∧ y = 0 := by
      rw [← Matrix.ext_iff]
      simp [sliceW, Fin.forall_fin_two]
      tauto
    rw [Ne, zero, neg_eq_zero, pow_eq_zero_iff two_ne_zero]
    tauto

variable {K}

/-- Multiplying one site by `c` multiplies the tensor by `c`. -/
theorem map_scale {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
    [∀ v, Module K (H v)] (v : V) (c : K) (T : ⨂[K] v, H v) :
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) v (c • LinearMap.id)) T =
      c • T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm c a]
    congr 1
    rw [← Function.update_eq_self v x, ← MultilinearMap.map_update_smul]
    congr 1
    funext u
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  | add T T' h h' => rw [map_add, h, h', smul_add]

/-- Scaling by `c ≠ 0` can be undone, so it preserves tensor rank. For `c = 0` the tensor
becomes zero, of tensor rank `0`. -/
theorem exercise15 (c : K) :
    (c ≠ 0 → tensorRank (c • w K) = tensorRank (w K)) ∧ tensorRank ((0 : K) • w K) = 0 := by
  have le : ∀ (a : K) (T : ⨂[K] _ : Fin 3, (Fin 2 → K)), tensorRank (a • T) ≤ tensorRank T :=
    fun a T => map_scale 0 a T ▸ tensorRank_map_le _ T
  refine ⟨fun hc => le_antisymm (le c _) ?_, by rw [zero_smul, tensorRank_zero]⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using le c⁻¹ (c • w K)

/-- The proof for `W` uses no division by `2`, so it holds in characteristic two. There the
determinant `-x²` equals `x²`. -/
theorem exercise20 [CharP K 2] : tensorRank (w K) = 3 ∧
    ∀ x y : K, (x • sliceW K 0 + y • sliceW K 1).det = x ^ 2 ∧
      ((x • sliceW K 0 + y • sliceW K 1).det = 0 ↔ x = 0) := by
  refine ⟨(tensorRank_ghz_w K).2, fun x y => ?_⟩
  rw [det_slices, CharTwo.neg_eq]
  exact ⟨rfl, pow_eq_zero_iff two_ne_zero⟩

end Slices

/-! ## A product with a pair -/

section ProductPair

variable (K : Type*) [Field K]

/-- `P = e₀ ⊗ (e₀ ⊗ e₀ + e₁ ⊗ e₁)`. -/
noncomputable def productPair : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  simpleBasis K ![0, 0, 0] + simpleBasis K ![0, 1, 1]

variable {K}

theorem coefficients_productPair (j : Fin 3 → Fin 2) :
    standardCoefficients K (productPair K) j =
      (if j 0 = 0 then 1 else 0) * if j 1 = j 2 then 1 else 0 := by
  rw [productPair, coefficients_add, coefficients_simpleBasis, coefficients_simpleBasis]
  have cases : ∀ j : Fin 3 → Fin 2, (j = ![0, 0, 0] ∨ j = ![0, 1, 1]) ↔ j 0 = 0 ∧ j 1 = j 2 := by
    decide
  have exclusive : ∀ j : Fin 3 → Fin 2, j = ![0, 0, 0] → j ≠ ![0, 1, 1] := by decide
  have := cases j
  have := exclusive j
  split_ifs <;> simp_all

/-- Local maps with the given matrices send basis tensors to simple tensors of columns. -/
theorem map_simpleBasis (A : Fin 3 → Matrix (Fin 2) (Fin 2) K) (i : Fin 3 → Fin 2) :
    PiTensorProduct.map (fun v => Matrix.toLin' (A v)) (simpleBasis K i) =
      PiTensorProduct.tprod K fun v => (A v).col (i v) := by
  rw [simpleBasis, PiTensorProduct.map_tprod]
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]

/-- The cut ranks of `P` are `1`, `2`, `2` and its tensor rank is `2`. It is a restriction of `G`
and of `W`, and neither of them is a restriction of `P`. -/
theorem product_pair :
    (cutRank {0} (standardCoefficients K (productPair K)) = 1 ∧
      cutRank {1} (standardCoefficients K (productPair K)) = 2 ∧
      cutRank {2} (standardCoefficients K (productPair K)) = 2) ∧
    tensorRank (productPair K) = 2 ∧
    (LocalMaps.restriction (productPair K) (ghz K) ∧
      LocalMaps.restriction (productPair K) (w K)) ∧
    ¬LocalMaps.restriction (ghz K) (productPair K) ∧
    ¬LocalMaps.restriction (w K) (productPair K) := by
  have first : cutRank {0} (standardCoefficients K (productPair K)) = 1 := by
    apply le_antisymm
    · have product : flattening {0} (standardCoefficients K (productPair K)) = Matrix.vecMulVec
          (fun r => if r ⟨0, by decide⟩ = 0 then 1 else 0)
          (fun c => if c ⟨1, by decide⟩ = c ⟨2, by decide⟩ then 1 else 0) := by
        ext r c
        exact coefficients_productPair _
      rw [cutRank, product]
      exact Matrix.rank_vecMulVec_le _ _
    · refine le_rank_of_det_ne_zero _ (fun _ _ => 0) (fun _ _ => 0) ?_
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, flattening, coefficients_productPair]
      simp [joinLabels, Equiv.piEquivPiSubtypeProd]
  have second : 2 ≤ cutRank {1} (standardCoefficients K (productPair K)) := by
    refine le_rank_of_det_ne_zero _ (fun p _ => p) (fun q u => if u.1 = 0 then 0 else q) ?_
    rw [show Matrix.submatrix _ _ _ = (1 : Matrix (Fin 2) (Fin 2) K) from ?_, Matrix.det_one]
    · exact one_ne_zero
    · ext p q
      rw [Matrix.submatrix_apply, flattening, coefficients_productPair, Matrix.one_apply]
      exact one_mul _
  have third : 2 ≤ cutRank {2} (standardCoefficients K (productPair K)) := by
    refine le_rank_of_det_ne_zero _ (fun p _ => p) (fun q u => if u.1 = 0 then 0 else q) ?_
    rw [show Matrix.submatrix _ _ _ = (1 : Matrix (Fin 2) (Fin 2) K) from ?_, Matrix.det_one]
    · exact one_ne_zero
    · ext p q
      rw [Matrix.submatrix_apply, flattening, coefficients_productPair, Matrix.one_apply]
      exact (one_mul _).trans (if_congr eq_comm rfl rfl)
  have not_from : ∀ T : ⨂[K] _ : Fin 3, (Fin 2 → K),
      2 ≤ cutRank {0} (standardCoefficients K T) → ¬LocalMaps.restriction T (productPair K) := by
    rintro T h ⟨A, rfl⟩
    have := h.trans (rank_map_le {0} (fun _ => Pi.basisFun K (Fin 2)) (fun _ => Pi.basisFun K _) A _)
    rw [first] at this
    omega
  refine ⟨⟨first, le_antisymm (cutRank_singleton_le 1 _) second,
    le_antisymm (cutRank_singleton_le 2 _) third⟩, le_antisymm (tensorRank_le ?_) ?_, ⟨?_, ?_⟩,
    not_from _ (two_le_cutRank_ghz 0), not_from _ (two_le_cutRank_w 0)⟩
  · exact ⟨![fun v => Pi.single (![0, 0, 0] v) 1, fun v => Pi.single (![0, 1, 1] v) 1], by
      simp [productPair, simpleBasis, Fin.sum_univ_two]⟩
  · exact second.trans ((isSumOfSimple_tensorRank _).cutRank_le _ _)
  · refine ⟨fun v => Matrix.toLin' (![!![1, 1; 0, 0], 1, 1] v), ext_coefficients fun j => ?_⟩
    rw [ghz, map_add, map_simpleBasis, map_simpleBasis, coefficients_add, coefficients_tprod,
      coefficients_tprod, coefficients_productPair]
    generalize j 0 = a, j 1 = b, j 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.col_apply]
  · refine ⟨fun v => Matrix.toLin' (![!![1, 0; 0, 0], 1, !![0, 1; 1, 0]] v),
      ext_coefficients fun j => ?_⟩
    rw [w, map_add, map_add, map_simpleBasis, map_simpleBasis, map_simpleBasis, coefficients_add,
      coefficients_add, coefficients_tprod, coefficients_tprod, coefficients_tprod,
      coefficients_productPair]
    generalize j 0 = a, j 1 = b, j 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Matrix.col_apply]

end ProductPair

/-! ## A path network for W -/

section WPath

/-- The path with sites 1, 2, 3 and wires 12 and 23. -/
def shortPath : Multigraph (Fin 3) (Fin 2) where
  tail := Fin.castSucc
  head := Fin.succ
  no_loops := by decide

/-- The wires record whether a label `1` has already appeared. -/
def wArrays (K : Type*) [Field K] : Arrays shortPath K (fun _ => Fin 2) (fun _ => Fin 2)
  | 0, i, s => if i = s ⟨0, by decide⟩ then 1 else 0
  | 1, j, s => if (s ⟨0, by decide⟩ : Fin 2).val + j.val = (s ⟨1, by decide⟩ : Fin 2).val
      then 1 else 0
  | 2, k, s => if (s ⟨1, by decide⟩ : Fin 2).val + k.val = 1 then 1 else 0

/-- Dimension `2` is enough for both wires, and neither can have a smaller dimension. -/
theorem w_path_network (K : Type*) [Field K] :
    network shortPath (wArrays K) = standardCoefficients K (w K) ∧
    ∀ (d : Fin 2 → ℕ) (t : Arrays shortPath K (fun _ => Fin 2) (fun e => Fin (d e))),
      network shortPath t = standardCoefficients K (w K) → 2 ≤ d 0 ∧ 2 ≤ d 1 := by
  constructor
  · funext j
    have term : ∀ x : Fin 2 → Fin 2, ∏ v, wArrays K v (j v) (fun e => x e) =
        if j 0 = x 0 ∧ (x 0).val + (j 1).val = (x 1).val ∧ (x 1).val + (j 2).val = 1
          then 1 else 0 := fun x => by
      rw [Fin.prod_univ_three]
      simp only [wArrays, ite_and, ite_mul, one_mul, zero_mul]
    have count : ∀ j : Fin 3 → Fin 2, (Finset.univ.filter fun x : Fin 2 → Fin 2 =>
        j 0 = x 0 ∧ (x 0).val + (j 1).val = (x 1).val ∧ (x 1).val + (j 2).val = 1).card =
        (if j = ![1, 0, 0] then 1 else 0) + (if j = ![0, 1, 0] then 1 else 0) +
          if j = ![0, 0, 1] then 1 else 0 := by decide +kernel
    rw [network]
    simp only [term]
    rw [Finset.sum_boole, count, coefficients_w]
    push_cast
    rfl
  · intro d t h
    have left := (h ▸ two_le_cutRank_w (K := K) 0).trans (rank_le_crossing_product {0} t)
    have right := (h ▸ two_le_cutRank_w (K := K) 2).trans (rank_le_crossing_product {2} t)
    have first : Finset.univ.filter (shortPath.Crosses {0}) = {0} := by decide
    have last : Finset.univ.filter (shortPath.Crosses {2}) = {1} := by decide
    rw [crossingProduct, first, Finset.prod_singleton, Fintype.card_fin] at left
    rw [crossingProduct, last, Finset.prod_singleton, Fintype.card_fin] at right
    exact ⟨left, right⟩

end WPath

/-! ## The even tensor -/

section Even

variable (K : Type*) [Field K]

/-- The sum of `e_i ⊗ e_j ⊗ e_k` over the labels with `i + j + k` even. -/
noncomputable def evenTensor : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  simpleBasis K ![0, 0, 0] + simpleBasis K ![0, 1, 1] + simpleBasis K ![1, 0, 1] +
    simpleBasis K ![1, 1, 0]

variable {K}

/-- If `2 ≠ 0`, invertible local maps turn `F` into `G`. No local maps turn `F` into `W`. -/
theorem even_tensor (two : (2 : K) ≠ 0) :
    (∃ A : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ v, Function.Bijective (A v)) ∧
      PiTensorProduct.map A (evenTensor K) = ghz K) ∧
    ¬LocalMaps.restriction (w K) (evenTensor K) := by
  -- `e₀ ↦ e₀ + e₁` and `e₁ ↦ e₀ - e₁`, with a factor `1/2` at the last site.
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) K :=
    ![!![1, 1; 1, -1], !![1, 1; 1, -1], !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹]]
  let N : Fin 3 → Matrix (Fin 2) (Fin 2) K :=
    ![!![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹], !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹], !![1, 1; 1, -1]]
  have half : (2 : K)⁻¹ + 2⁻¹ = 1 := by field_simp; norm_num
  have inverse : ∀ v, M v * N v = 1 ∧ N v * M v = 1 := fun v => by
    fin_cases v <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two, half]
  have image : PiTensorProduct.map (fun v => Matrix.toLin' (M v)) (ghz K) = evenTensor K := by
    refine ext_coefficients fun j => ?_
    rw [ghz, map_add, map_simpleBasis, map_simpleBasis, coefficients_add, coefficients_tprod,
      coefficients_tprod, evenTensor]
    simp only [coefficients_add, coefficients_simpleBasis]
    have vector : j = ![j 0, j 1, j 2] := by funext v; fin_cases v <;> rfl
    rw [vector]
    generalize j 0 = a, j 1 = b, j 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [M, Matrix.col_apply, half]
  have maps : ∀ v, Matrix.toLin' (N v) ∘ₗ Matrix.toLin' (M v) = LinearMap.id := fun v => by
    rw [← Matrix.toLin'_mul, (inverse v).2, Matrix.toLin'_one]
  have maps' : ∀ v, Matrix.toLin' (M v) ∘ₗ Matrix.toLin' (N v) = LinearMap.id := fun v => by
    rw [← Matrix.toLin'_mul, (inverse v).1, Matrix.toLin'_one]
  refine ⟨⟨fun v => Matrix.toLin' (N v), fun v => ?_, ?_⟩, fun h => ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨Matrix.toLin' (M v),
      fun x => LinearMap.congr_fun (maps' v) x, fun x => LinearMap.congr_fun (maps v) x⟩
  · rw [← image, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp only [maps, PiTensorProduct.map_id, LinearMap.id_apply]
  · exact (ghz_w_incomparable K).1 (LocalMaps.restriction_trans ⟨_, image.symm⟩ h)

end Even

/-! ## Tensor rank as a restriction -/

section RankAsRestriction

variable {K : Type*} [Field K]

/-- Unused terms can be zero. -/
theorem IsSumOfSimple.mono {V : Type*} [Nonempty V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
    [∀ v, Module K (H v)] {T : ⨂[K] v, H v} {r q : ℕ} (h : IsSumOfSimple T r) (le : r ≤ q) :
    IsSumOfSimple T q := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Fin.append u fun _ _ => 0, ?_⟩
  have zero : PiTensorProduct.tprod K (fun v => (0 : H v)) = 0 :=
    (PiTensorProduct.tprod K).map_coord_zero v rfl
  simp [Fin.sum_univ_add, zero]

/-- If `T` is a sum of `q` simple tensors, send `e_l` to the factors of the `l`-th one. Conversely,
local maps send the `q` simple tensors of `Δ₃(q)` to `q` simple tensors. -/
theorem tensorRank_le_iff {H : Fin 3 → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)]
    (T : ⨂[K] v, H v) (q : ℕ) :
    tensorRank T ≤ q ↔ LocalMaps.restriction T (LocalMaps.sharedLabelTensor K q) := by
  constructor
  · intro le
    obtain ⟨u, hu⟩ := IsSumOfSimple.mono (isSumOfSimple_tensorRank T) le
    refine ⟨fun v => (Pi.basisFun K (Fin q)).constr K fun l => u l v, ?_⟩
    rw [LocalMaps.sharedLabelTensor, map_sum, hu]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PiTensorProduct.map_tprod]
    congr 1
    funext v
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
  · rintro ⟨A, rfl⟩
    exact tensorRank_le (IsSumOfSimple.map ⟨fun l _ => Pi.single l 1, rfl⟩ A)

/-- A three-site tensor has tensor rank at most `q` exactly when it is a restriction of
`Δ₃(q)`. So `W` is a restriction of `Δ₃(q)` exactly when `q ≥ 3`. -/
theorem rank_as_restriction :
    (∀ {H : Fin 3 → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)] (T : ⨂[K] v, H v)
      (q : ℕ), tensorRank T ≤ q ↔ LocalMaps.restriction T (LocalMaps.sharedLabelTensor K q)) ∧
    ∀ q, LocalMaps.restriction (w K) (LocalMaps.sharedLabelTensor K q) ↔ 3 ≤ q :=
  ⟨tensorRank_le_iff, fun q => by rw [← tensorRank_le_iff, (tensorRank_ghz_w K).2]⟩

end RankAsRestriction

end ATG.Exercises.ChapterThree
