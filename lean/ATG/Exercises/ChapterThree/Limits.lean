import ATG.Exercises.ChapterThree.ManySites
import ATG.Exercises.ChapterThree.GHZW
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Exercise solutions for chapter 3: limits

Tensor rank can jump up in a limit: `W`, of tensor rank `3`, is a limit of tensors of rank at
most `2`. Cut rank cannot, because it is described by minors, which are continuous.
-/

open scoped BigOperators TensorProduct Topology
open Filter

namespace ATG.Exercises.ChapterThree

open ATG.Tensor.Cuts

/-! ## Rank and minors -/

section Minors

variable {K : Type*} [Field K]

/-- A matrix of rank at least `d` has `d` independent columns. -/
theorem exists_independent_columns {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n K) {d : ℕ}
    (h : d ≤ M.rank) : ∃ c : Fin d → n, LinearIndependent K fun i => M.col (c i) := by
  classical
  obtain ⟨κ, a, injective, span, independent⟩ := exists_linearIndependent' K M.col
  have : Fintype κ := Fintype.ofInjective a injective
  have count : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← span, finrank_span_eq_card independent]
  let e : Fin d ↪ κ := (Fin.castLEEmb (h.trans_eq count.symm)).trans (Fintype.equivFin κ).symm
  exact ⟨a ∘ e, independent.comp e e.injective⟩

/-- A matrix has rank at most `r` exactly when all its `(r+1) × (r+1)` minors are zero. -/
theorem rank_le_iff_minors {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n K) (r : ℕ) :
    M.rank ≤ r ↔ ∀ (rows : Fin (r + 1) → m) (columns : Fin (r + 1) → n),
      (M.submatrix rows columns).det = 0 := by
  constructor
  · intro small rows columns
    by_contra det
    have := le_rank_of_det_ne_zero M rows columns det
    omega
  · intro zero
    by_contra large
    -- Choose independent columns, and then independent rows of the matrix that they form.
    obtain ⟨c, hc⟩ := exists_independent_columns M (d := r + 1) (by omega)
    have full : (M.submatrix id c).transpose.rank = r + 1 := by
      have : LinearIndependent K (M.submatrix id c).transpose.row := hc
      simpa using this.rank_matrix
    obtain ⟨b, hb⟩ := exists_independent_columns (M.submatrix id c).transpose full.ge
    have unit : IsUnit (M.submatrix b c) := Matrix.linearIndependent_rows_iff_isUnit.mp hb
    exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero (zero b c)

end Minors

/-! ## Cut rank in a limit -/

section CutRank

variable {K : Type*} [NormedField K] {V : Type*} [Fintype V] [DecidableEq V] {O : V → Type*}
  [∀ v, Fintype (O v)]

/-- If the coefficients of `T_m` converge to those of `T` and each `T_m` has cut rank at most
`r` at `S`, so has `T`. Each minor is a polynomial in the coefficients, hence continuous. -/
theorem cut_rank_limit (S : Finset V) {r : ℕ} {T : ℕ → (∀ v, O v) → K} {limit : (∀ v, O v) → K}
    (small : ∀ m, cutRank S (T m) ≤ r)
    (converge : ∀ o, Tendsto (fun m => T m o) atTop (𝓝 (limit o))) : cutRank S limit ≤ r := by
  refine (rank_le_iff_minors _ r).mpr fun rows columns => ?_
  have continuous : Continuous fun U : (∀ v, O v) → K =>
      ((flattening S U).submatrix rows columns).det :=
    Continuous.matrix_det (continuous_matrix fun i j => continuous_apply _)
  have minors := (continuous.tendsto limit).comp (tendsto_pi_nhds.mpr converge)
  refine tendsto_nhds_unique minors (tendsto_const_nhds.congr fun m => ?_)
  exact ((rank_le_iff_minors _ r).mp (small m) rows columns).symm

end CutRank

/-! ## W as a limit -/

section W

variable (K : Type*) [NormedField K]

/-- `W_ε = ((e₀ + ε e₁)^⊗3 - e₀^⊗3) / ε`. -/
noncomputable def nearW (ε : K) : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  ε⁻¹ • (PiTensorProduct.tprod K (fun _ => Pi.single 0 1 + ε • Pi.single 1 1) -
    PiTensorProduct.tprod K fun _ => Pi.single 0 1)

/-- Expanding the product gives `W`, a term with `ε` and a term with `ε²`. -/
theorem coefficients_nearW {ε : K} (hε : ε ≠ 0) (j : Fin 3 → Fin 2) :
    standardCoefficients K (nearW K ε) j = standardCoefficients K (w K) j +
      ε * (standardCoefficients K (simpleBasis K ![1, 1, 0]) j +
        standardCoefficients K (simpleBasis K ![1, 0, 1]) j +
        standardCoefficients K (simpleBasis K ![0, 1, 1]) j) +
      ε ^ 2 * standardCoefficients K (simpleBasis K ![1, 1, 1]) j := by
  have expand : standardCoefficients K (nearW K ε) j =
      ε⁻¹ * (standardCoefficients K (PiTensorProduct.tprod K
        (fun _ => Pi.single 0 1 + ε • Pi.single 1 1)) j -
        standardCoefficients K (PiTensorProduct.tprod K fun _ => Pi.single 0 1) j) := by
    simp only [standardCoefficients, coefficients, nearW, map_smul, map_sub, Finsupp.smul_apply,
      Finsupp.sub_apply, smul_eq_mul]
  have vector : j = ![j 0, j 1, j 2] := by funext v; fin_cases v <;> rfl
  rw [expand, coefficients_tprod, coefficients_tprod, vector, coefficients_w_slice]
  simp only [coefficients_simpleBasis]
  generalize j 0 = a, j 1 = b, j 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sliceW] <;> field_simp

/-- `W_ε` has tensor rank at most `2`, and its coefficients tend to those of `W`. -/
theorem w_limit_two_terms :
    (∀ ε : K, ε ≠ 0 → tensorRank (nearW K ε) ≤ 2) ∧
    ∀ j, Tendsto (fun ε => standardCoefficients K (nearW K ε) j) (𝓝[≠] 0)
      (𝓝 (standardCoefficients K (w K) j)) := by
  constructor
  · intro ε _
    refine tensorRank_le ?_
    have terms := isSumOfSimple_smul (V := Fin 3) ![ε⁻¹, -ε⁻¹]
      ![fun _ => (Pi.single 0 1 + ε • Pi.single 1 1 : Fin 2 → K), fun _ => Pi.single 0 1]
    convert terms using 1
    rw [nearW, Fin.sum_univ_two, smul_sub, sub_eq_add_neg]
    exact congrArg _ (neg_smul _ _).symm
  · intro j
    generalize ha : standardCoefficients K (simpleBasis K ![1, 1, 0]) j +
      standardCoefficients K (simpleBasis K ![1, 0, 1]) j +
      standardCoefficients K (simpleBasis K ![0, 1, 1]) j = a
    generalize hb : standardCoefficients K (simpleBasis K ![1, 1, 1]) j = b
    have continuous : Continuous fun ε : K =>
        standardCoefficients K (w K) j + ε * a + ε ^ 2 * b := by fun_prop
    have limit := (continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      at limit
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [coefficients_nearW K hε, ha, hb]

/-- Tensor rank can jump up in a limit, and cut rank cannot. -/
theorem w_limit :
    (tensorRank (w K) = 3 ∧ (∀ ε : K, ε ≠ 0 → tensorRank (nearW K ε) ≤ 2) ∧
      ∀ j, Tendsto (fun ε => standardCoefficients K (nearW K ε) j) (𝓝[≠] 0)
        (𝓝 (standardCoefficients K (w K) j))) ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {O : V → Type*} [∀ v, Fintype (O v)] (S : Finset V)
      {r : ℕ} {T : ℕ → (∀ v, O v) → K} {limit : (∀ v, O v) → K},
      (∀ m, cutRank S (T m) ≤ r) → (∀ o, Tendsto (fun m => T m o) atTop (𝓝 (limit o))) →
        cutRank S limit ≤ r :=
  ⟨⟨(tensorRank_ghz_w K).2, w_limit_two_terms K⟩, fun S => cut_rank_limit S⟩

end W

end ATG.Exercises.ChapterThree
