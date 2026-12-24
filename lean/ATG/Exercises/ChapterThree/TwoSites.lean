import ATG.Exercises.ChapterThree.GHZW

/-!
# Exercise solutions for chapter 3: two sites and three sites

On two sites, equal cut rank means that invertible local maps turn one tensor into the other.
On three sites the same argument gives a map that acts on two sites together.
-/

open scoped BigOperators TensorProduct Kronecker

namespace ATG.Exercises.ChapterThree

open ATG.Tensor ATG.Tensor.Cuts

variable {K : Type*} [Field K]

/-! ## Two sites -/

section TwoSites

/-- Row and column operations bring two square matrices of equal rank to the same diagonal
matrix, so they turn one into the other. -/
theorem exists_units_of_rank_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (h : M.rank = N.rank) :
    ∃ P Q : Matrix (Fin n) (Fin n) K, IsUnit P ∧ IsUnit Q ∧ P * M * Q.transpose = N := by
  obtain ⟨V, U, e, hV, hU, normal⟩ := Matrix.exists_rank_normal_form M
  obtain ⟨V', U', e', hV', hU', normal'⟩ := Matrix.exists_rank_normal_form N
  generalize M.rank = r at e normal h
  subst h
  -- The two normal forms differ only in the order of the rows and columns.
  let σ : Fin n ≃ Fin n := e'.trans e.symm
  have same : V' * N * U' = V.submatrix σ id * M * U.submatrix id σ := by
    calc V' * N * U' = (V * M * U).submatrix σ σ := by
          rw [normal', normal, Matrix.submatrix_submatrix]
          congr 1 <;> funext i <;> simp [σ]
      _ = V.submatrix σ id * M * U.submatrix id σ := by
          rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
            Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  have unitV : IsUnit (V.submatrix σ id) :=
    (Matrix.isUnit_submatrix_equiv σ (Equiv.refl _)).mpr hV
  have unitU : IsUnit (U.submatrix id σ) :=
    (Matrix.isUnit_submatrix_equiv (Equiv.refl _) σ).mpr hU
  obtain ⟨v, rfl⟩ := hV'
  obtain ⟨u, rfl⟩ := hU'
  refine ⟨(↑v⁻¹ : Matrix _ _ K) * V.submatrix σ id,
    (U.submatrix id σ * (↑u⁻¹ : Matrix _ _ K)).transpose, v⁻¹.isUnit.mul unitV,
    (Matrix.isUnit_transpose _).mpr (unitU.mul u⁻¹.isUnit), ?_⟩
  rw [Matrix.transpose_transpose]
  calc (↑v⁻¹ : Matrix _ _ K) * V.submatrix σ id * M * (U.submatrix id σ * (↑u⁻¹ : Matrix _ _ K))
      = (↑v⁻¹ : Matrix _ _ K) * (V.submatrix σ id * M * U.submatrix id σ) *
          (↑u⁻¹ : Matrix _ _ K) := by simp only [Matrix.mul_assoc]
    _ = N := by
      rw [← same]
      simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The matrix of `(P ⊗ Q) T` is `P M Qᵀ`, where `M` is the matrix of `T`. -/
theorem pairMatrix_map (A : Fin 2 → Matrix (Fin 2) (Fin 2) K) (T : ⨂[K] _ : Fin 2, (Fin 2 → K)) :
    pairMatrix (fun _ => Pi.basisFun K (Fin 2)) (PiTensorProduct.map (fun v => (A v).toLin') T) =
      A 0 * pairMatrix (fun _ => Pi.basisFun K (Fin 2)) T * (A 1).transpose := by
  ext i j
  have labels : Function.Bijective fun p : Fin 2 × Fin 2 =>
      (pair (L := fun _ => Fin 2) p.1 p.2 : Fin 2 → Fin 2) := by decide
  rw [pairMatrix, coefficients_map (fun _ => Pi.basisFun K (Fin 2))
    (fun _ => Pi.basisFun K (Fin 2)), ← labels.sum_comp]
  simp only [Fin.prod_univ_two, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, pairMatrix, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', pair]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- An invertible matrix is a bijective map. -/
theorem bijective_toLin' {n : ℕ} {P : Matrix (Fin n) (Fin n) K} (h : IsUnit P) :
    Function.Bijective P.toLin' := by
  obtain ⟨p, rfl⟩ := h
  refine Function.bijective_iff_has_inverse.mpr ⟨Matrix.toLin' (↑p⁻¹ : Matrix _ _ K), fun x => ?_,
    fun x => ?_⟩
  · rw [← Matrix.toLin'_mul_apply, Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
  · rw [← Matrix.toLin'_mul_apply, Units.mul_inv, Matrix.toLin'_one, LinearMap.id_apply]

/-- If two tensors on two sites have the same cut rank, invertible local maps turn one into
the other. -/
theorem two_sites_equivalent (M N : ⨂[K] _ : Fin 2, (Fin 2 → K))
    (h : cutRank {0} (coefficients (fun _ => Pi.basisFun K (Fin 2)) M) =
      cutRank {0} (coefficients (fun _ => Pi.basisFun K (Fin 2)) N)) :
    ∃ A : Fin 2 → (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ v, Function.Bijective (A v)) ∧
      PiTensorProduct.map A M = N := by
  rw [cutRank_eq_pairMatrix, cutRank_eq_pairMatrix] at h
  obtain ⟨P, Q, hP, hQ, turn⟩ := exists_units_of_rank_eq _ _ h
  refine ⟨fun v => (![P, Q] v).toLin', fun v => bijective_toLin' ?_, ?_⟩
  · fin_cases v
    · exact hP
    · exact hQ
  · have matrices := (pairMatrix_map ![P, Q] M).trans turn
    refine (Basis.piTensorProduct fun _ => Pi.basisFun K (Fin 2)).repr.injective
      (Finsupp.ext fun l => ?_)
    have vector : l = pair (L := fun _ => Fin 2) (l 0) (l 1) := by
      funext v
      match v with
      | 0 => rfl
      | 1 => rfl
    rw [vector]
    exact congrFun (congrFun matrices (l 0)) (l 1)

end TwoSites

/-! ## Three sites -/

section ThreeSites

/-- The flattening at the first of three sites, with a pair of labels for each column. -/
noncomputable def firstFlattening (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) :
    Matrix (Fin 2) (Fin 2 × Fin 2) K :=
  fun i p => standardCoefficients K T ![i, p.1, p.2]

/-- The flattening of `(P ⊗ Q ⊗ R) T` is `P F (Q ⊗ R)ᵀ`, where `F` is the flattening of `T`. -/
theorem firstFlattening_map (A : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) :
    firstFlattening (PiTensorProduct.map (fun v => (A v).toLin') T) =
      A 0 * firstFlattening T * (A 1 ⊗ₖ A 2).transpose := by
  ext i ⟨j, k⟩
  have labels : Function.Bijective fun p : (Fin 2 × Fin 2) × Fin 2 =>
      (![p.2, p.1.1, p.1.2] : Fin 3 → Fin 2) := by decide
  rw [firstFlattening, standardCoefficients, coefficients_map (fun _ => Pi.basisFun K (Fin 2))
    (fun _ => Pi.basisFun K (Fin 2)), ← labels.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_three, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, firstFlattening, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

variable (K)

/-- Invertible matrices `P` and `Q` with `P M_W Qᵀ = M_G` exist, but `Q` acts on the second and
third sites together. No `Q` that is a product of maps at these sites works, so no invertible
local maps turn `W` into `G`. -/
theorem three_sites_error :
    (∃ (P : Matrix (Fin 2) (Fin 2) K) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K),
      IsUnit P ∧ IsUnit Q ∧ P * firstFlattening (w K) * Q.transpose = firstFlattening (ghz K)) ∧
    (∀ P Q R : Matrix (Fin 2) (Fin 2) K,
      P * firstFlattening (w K) * (Q ⊗ₖ R).transpose ≠ firstFlattening (ghz K)) ∧
    ¬∃ A : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ v, Function.Bijective (A v)) ∧
      PiTensorProduct.map A (w K) = ghz K := by
  refine ⟨?_, fun P Q R turn => ?_, fun ⟨A, _, h⟩ => (ghz_w_incomparable K).2 ⟨A, h.symm⟩⟩
  · -- `P` exchanges the rows. The row operations of `Qᵀ` send the columns
    -- `00, 01, 10, 11` to `00, 01, 11 - 01, 10`.
    let P : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := fun p q =>
      ![![!![1, 0; 0, 0], !![0, 1; 0, 0]], ![!![0, -1; 0, 1], !![0, 0; 1, 0]]] p.1 p.2 q.1 q.2
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := fun p q =>
      ![![!![1, 0; 0, 0], !![0, 1; 0, 0]], ![!![0, 0; 0, 1], !![0, 1; 1, 0]]] p.1 p.2 q.1 q.2
    have unitP : P * P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have unitC : C * D = 1 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [C, D, Fin.sum_univ_two]
    refine ⟨P, C.transpose, IsUnit.of_mul_eq_one _ unitP,
      (Matrix.isUnit_transpose _).mpr (IsUnit.of_mul_eq_one _ unitC), ?_⟩
    rw [Matrix.transpose_transpose]
    ext i ⟨j, k⟩
    have hw : ∀ i j k, firstFlattening (w K) i (j, k) = sliceW K i j k := coefficients_w_slice
    have hg : ∀ i j k, firstFlattening (ghz K) i (j, k) = sliceG K i j k := (exercise11 K).1
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hw, hg]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [P, C, sliceW, sliceG]
  · refine (ghz_w_incomparable K).2 ⟨fun v => (![P, Q, R] v).toLin', ext_coefficients fun j => ?_⟩
    have vector : j = ![j 0, j 1, j 2] := by funext v; fin_cases v <;> rfl
    rw [vector]
    exact (congrFun (congrFun ((firstFlattening_map ![P, Q, R] (w K)).trans turn) (j 0))
      (j 1, j 2)).symm

/-- On two sites equal cut rank is enough, and on three sites it is not. -/
theorem two_sites_error :
    (∀ M N : ⨂[K] _ : Fin 2, (Fin 2 → K),
      cutRank {0} (coefficients (fun _ => Pi.basisFun K (Fin 2)) M) =
        cutRank {0} (coefficients (fun _ => Pi.basisFun K (Fin 2)) N) →
      ∃ A : Fin 2 → (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ v, Function.Bijective (A v)) ∧
        PiTensorProduct.map A M = N) ∧
    cutRank {0} (standardCoefficients K (w K)) = cutRank {0} (standardCoefficients K (ghz K)) ∧
    ¬∃ A : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 2 → K), (∀ v, Function.Bijective (A v)) ∧
      PiTensorProduct.map A (w K) = ghz K :=
  ⟨two_sites_equivalent, (ghz_w K 0).2.trans (ghz_w K 0).1.symm, (three_sites_error K).2.2⟩

end ThreeSites

end ATG.Exercises.ChapterThree
