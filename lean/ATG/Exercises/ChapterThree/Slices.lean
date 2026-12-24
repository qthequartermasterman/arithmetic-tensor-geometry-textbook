import ATG.Exercises.ChapterThree.TwoSites

/-!
# Exercise solutions for chapter 3: the slice test

A tensor with cut rank `2` at the first site has tensor rank `2` exactly when the plane spanned
by its two slices contains two independent matrices of rank one.
-/

open scoped BigOperators TensorProduct

namespace ATG.Exercises.ChapterThree

open ATG.Tensor.Cuts

variable {K : Type*} [Field K]

/-- The two slices of a tensor at the first site. -/
noncomputable def slice (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) (i : Fin 2) : Matrix (Fin 2) (Fin 2) K :=
  fun j k => standardCoefficients K T ![i, j, k]

/-- The cut rank at the first site is the rank of the matrix whose rows are the slices. -/
theorem cutRank_eq_firstFlattening (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) :
    cutRank {0} (standardCoefficients K T) = (firstFlattening T).rank := by
  have join : ∀ r c, joinLabels (O := fun _ : Fin 3 => Fin 2) {0} r c =
      ![r ⟨0, by decide⟩, c ⟨1, by decide⟩, c ⟨2, by decide⟩] := by
    intro r c
    funext v
    fin_cases v
    · exact joinLabels_mem (O := fun _ : Fin 3 => Fin 2) {0} r c ⟨0, by decide⟩
    · exact joinLabels_notMem (O := fun _ : Fin 3 => Fin 2) {0} r c ⟨1, by decide⟩
    · exact joinLabels_notMem (O := fun _ : Fin 3 => Fin 2) {0} r c ⟨2, by decide⟩
  apply le_antisymm
  · have same : flattening {0} (standardCoefficients K T) = (firstFlattening T).submatrix
        (fun r => r ⟨0, by decide⟩) (fun c => (c ⟨1, by decide⟩, c ⟨2, by decide⟩)) := by
      ext r c
      exact congrArg _ (join r c)
    rw [cutRank, same]
    exact Matrix.rank_submatrix_le _ _ _
  · have same : firstFlattening T = (flattening {0} (standardCoefficients K T)).submatrix
        (fun i _ => i) (fun p v => if v.1 = 1 then p.1 else p.2) := by
      ext i p
      exact (congrArg (standardCoefficients K T) (join (fun _ => i)
        (fun v => if v.1 = 1 then p.1 else p.2))).symm
    rw [same]
    exact Matrix.rank_submatrix_le _ _ _

/-- The cut rank at the first site is `2` exactly when the slices are independent. -/
theorem slices_independent_iff (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) :
    cutRank {0} (standardCoefficients K T) = 2 ↔ LinearIndependent K (slice T) := by
  let entries : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 2 × Fin 2 → K) :=
    { toFun := fun M p => M p.1 p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have injective : LinearMap.ker entries = ⊥ := LinearMap.ker_eq_bot.mpr fun M N h =>
    Matrix.ext fun j k => congrFun h (j, k)
  have rows : (firstFlattening T).row = entries ∘ slice T := rfl
  rw [cutRank_eq_firstFlattening, ← entries.linearIndependent_iff injective, ← rows,
    linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row, Fintype.card_fin,
    Set.finrank, eq_comm]

/-- Two independent matrices in a plane spanned by two matrices span the same plane. -/
theorem span_eq_of_independent {M A : Fin 2 → Matrix (Fin 2) (Fin 2) K}
    (independent : LinearIndependent K M) (inside : ∀ s, M s ∈ Submodule.span K (Set.range A)) :
    Submodule.span K (Set.range M) = Submodule.span K (Set.range A) := by
  refine Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr inside)) ?_
  rw [finrank_span_eq_card independent]
  exact finrank_range_le_card A

/-- The slice test. If `T = a₁ ⊗ M₁ + a₂ ⊗ M₂`, then `M₁` and `M₂` span the plane of the slices.
Conversely, two such matrices give an expression for `T` with two terms. -/
theorem slice_test_iff (T : ⨂[K] _ : Fin 3, (Fin 2 → K))
    (cut : cutRank {0} (standardCoefficients K T) = 2) :
    tensorRank T = 2 ↔ ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) K,
      (∀ s, M s ∈ Submodule.span K (Set.range (slice T))) ∧ (∀ s, (M s).rank = 1) ∧
        LinearIndependent K M := by
  have slices := (slices_independent_iff T).mp cut
  constructor
  · intro rank
    obtain ⟨u, hu⟩ := rank ▸ isSumOfSimple_tensorRank T
    let M : Fin 2 → Matrix (Fin 2) (Fin 2) K := fun s => Matrix.vecMulVec (u s 1) (u s 2)
    have combine : ∀ i, slice T i = ∑ s, u s 0 i • M s := by
      intro i
      ext j k
      rw [slice, hu]
      simp [standardCoefficients, coefficients, Fin.prod_univ_three, M, Matrix.sum_apply,
        Matrix.vecMulVec_apply, mul_assoc]
    have same : Submodule.span K (Set.range (slice T)) = Submodule.span K (Set.range M) :=
      span_eq_of_independent slices fun i => by
        rw [combine]
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    have independent : LinearIndependent K M := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← same,
        finrank_span_eq_card slices]
    refine ⟨M, fun s => same ▸ Submodule.subset_span ⟨s, rfl⟩, fun s => ?_, independent⟩
    refine (rank_eq_one_iff _).mpr ⟨independent.ne_zero s, ?_⟩
    simp [M, Matrix.det_fin_two, Matrix.vecMulVec_apply]
    ring
  · rintro ⟨M, inside, one, independent⟩
    have same := span_eq_of_independent independent inside
    apply le_antisymm
    · -- Write the slices in the basis `M`, and each `M s` as a simple tensor.
      have combine : ∀ i, ∃ c : Fin 2 → K, ∑ s, c s • M s = slice T i := fun i =>
        (Submodule.mem_span_range_iff_exists_fun K).mp (same ▸ Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using combine
      have simple : ∀ s, ∃ x y : Fin 2 → K, ∀ j k, M s j k = x j * y k := by
        intro s
        obtain ⟨C, R, factor⟩ : ∃ (C : Matrix (Fin 2) (Fin 1) K) (R : Matrix (Fin 1) (Fin 2) K),
            M s = C * R := one s ▸ exists_factorization (M s)
        exact ⟨fun j => C j 0, R 0, fun j k => by rw [factor, Matrix.mul_apply]; simp⟩
      choose x y hxy using simple
      refine tensorRank_le ⟨fun s => ![fun i => c i s, x s, y s], ext_coefficients fun j => ?_⟩
      have vector : j = ![j 0, j 1, j 2] := by funext v; fin_cases v <;> rfl
      have entry := congrFun (congrFun (hc (j 0)) (j 1)) (j 2)
      rw [slice, ← vector] at entry
      rw [← entry, Fin.sum_univ_two, Fin.sum_univ_two, coefficients_add, coefficients_tprod,
        coefficients_tprod]
      simp [hxy, mul_assoc]
    · exact cut.symm.trans_le ((isSumOfSimple_tensorRank T).cutRank_le _ _)

/-- The slice test, and the tensor with slices `A = 1` and `B` the exchange of the two basis
vectors. There `det (xA + yB) = x² - y²`, so `A + B` and `A - B` have rank one. If `2 ≠ 0` they
are independent, and the tensor rank is `2`. -/
theorem slice_test :
    (∀ T : ⨂[K] _ : Fin 3, (Fin 2 → K), cutRank {0} (standardCoefficients K T) = 2 →
      (tensorRank T = 2 ↔ ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) K,
        (∀ s, M s ∈ Submodule.span K (Set.range (slice T))) ∧ (∀ s, (M s).rank = 1) ∧
          LinearIndependent K M)) ∧
    slice (evenTensor K) = ![1, !![0, 1; 1, 0]] ∧
    (∀ x y : K, (x • (1 : Matrix (Fin 2) (Fin 2) K) + y • !![0, 1; 1, 0]).det = x ^ 2 - y ^ 2) ∧
    ((2 : K) ≠ 0 → tensorRank (evenTensor K) = 2) := by
  have slices : slice (evenTensor K) = ![1, !![0, 1; 1, 0]] := by
    funext i
    ext j k
    simp only [slice, evenTensor, coefficients_add, coefficients_simpleBasis]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have det : ∀ x y : K,
      (x • (1 : Matrix (Fin 2) (Fin 2) K) + y • !![0, 1; 1, 0]).det = x ^ 2 - y ^ 2 := by
    intro x y
    simp [Matrix.det_fin_two]
    ring
  refine ⟨slice_test_iff, slices, det, fun two => ?_⟩
  have cut : cutRank {0} (standardCoefficients K (evenTensor K)) = 2 := by
    rw [slices_independent_iff, slices, LinearIndependent.pair_iff]
    intro x y h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp at h00 h01
    exact ⟨h00, h01⟩
  -- `A + y B` for `y = 1` and `y = -1`.
  let M : K → Matrix (Fin 2) (Fin 2) K := fun y => (1 : K) • 1 + y • !![0, 1; 1, 0]
  have inside : ∀ y, M y ∈ Submodule.span K (Set.range (slice (evenTensor K))) := fun y => by
    rw [slices]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have rank : ∀ y : K, y ^ 2 = 1 → (M y).rank = 1 := fun y hy => by
    refine (rank_eq_one_iff _).mpr ⟨fun zero => ?_, by rw [det, hy]; ring⟩
    have := congrFun (congrFun zero 0) 0
    simp [M] at this
  refine (slice_test_iff _ cut).mpr ⟨![M 1, M (-1)], fun s => ?_, fun s => ?_, ?_⟩
  · fin_cases s
    · exact inside 1
    · exact inside (-1)
  · fin_cases s
    · exact rank 1 (by ring)
    · exact rank (-1) (by ring)
  · rw [LinearIndependent.pair_iff]
    intro x y h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [M] at h00 h01
    have hx : 2 * x = 0 := by linear_combination h00 + h01
    have hy : 2 * y = 0 := by linear_combination h00 - h01
    exact ⟨(mul_eq_zero.mp hx).resolve_left two, (mul_eq_zero.mp hy).resolve_left two⟩

end ATG.Exercises.ChapterThree
