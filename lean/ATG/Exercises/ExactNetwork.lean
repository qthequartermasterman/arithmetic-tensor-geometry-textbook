import ATG.Tensor.ExactNetwork
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Examples and exercise solutions for the section on exact three-site networks

The file has two kinds of results, along with helper definitions and lemmas.

* **Checked examples** from the text come first: `two_label_product` and its
  consequence `two_label_cost`, then `sum_rank_larger` and `two_kinds_of_error`.
  These are not exercises.
* **Exercises** are in the section `Exercises`. A theorem that states an exercise,
  or one of its parts, has the checked solution as its proof, which follows the
  written solution.

No exercise requires a reader to use Lean.
-/

open scoped BigOperators

namespace ATG.Exercises.ExactNetwork

open ATG.Tensor.ExactNetwork

variable {K : Type} [Field K]

/-! ## Worked example: two labels -/

section WorkedExample

variable {AB AC BC : Type} [Fintype AB] [Fintype AC] [Fintype BC]
  {a : Matrix (Fin 2) (AB × AC) K} {b : Matrix (Fin 2) (AB × BC) K}
  {c : Matrix (Fin 2) (AC × BC) K}

/-- For `q = 2`, whole-number dimensions improve the bound. If `AB` has dimension
at least two, multiply by the cut at `C`, which does not cross `AB`. Otherwise
`AB` has dimension one, since dimension zero would contradict the cut at `A`. The
cuts at `B` and `A` then make the other two dimensions at least two. -/
theorem two_label_product (h : contract a b c = sharedLabel 2) :
    4 ≤ Fintype.card AB * Fintype.card BC * Fintype.card AC := by
  have hA := sharedLabel_cut_bound_A h
  have hB := sharedLabel_cut_bound_B h
  have hC := sharedLabel_cut_bound_C h
  generalize Fintype.card AB = x at *
  generalize Fintype.card BC = y at *
  generalize Fintype.card AC = z at *
  -- Either `x ≥ 2`, and the cut avoiding it gives `y z ≥ 2`, or `x = 1`.
  by_cases hx : 2 ≤ x
  · calc 4 = 2 * 2 := rfl
      _ ≤ x * (z * y) := Nat.mul_le_mul hx hC
      _ = x * y * z := by ring
  · have one : x = 1 := by
      have : x ≠ 0 := by rintro rfl; simp at hA
      omega
    subst one
    calc 4 = 2 * 2 := rfl
      _ ≤ (1 * y) * (1 * z) := Nat.mul_le_mul hB hA
      _ = 1 * y * z := by ring

/-- So every network that realizes the shared label for `q = 2` costs at least as
much as the path. -/
theorem two_label_cost (h : contract a b c = sharedLabel 2) :
    2 * Real.logb 2 2 ≤ Real.logb 2 (Fintype.card AB) + Real.logb 2 (Fintype.card BC) +
      Real.logb 2 (Fintype.card AC) := by
  have product := two_label_product h
  have hx : (Fintype.card AB : ℝ) ≠ 0 := by
    intro zero; rw [Nat.cast_eq_zero] at zero; simp [zero] at product
  have hy : (Fintype.card BC : ℝ) ≠ 0 := by
    intro zero; rw [Nat.cast_eq_zero] at zero; simp [zero] at product
  have hz : (Fintype.card AC : ℝ) ≠ 0 := by
    intro zero; rw [Nat.cast_eq_zero] at zero; simp [zero] at product
  rw [← Real.logb_mul hx hy, ← Real.logb_mul (mul_ne_zero hx hy) hz]
  calc 2 * Real.logb 2 2 = Real.logb 2 ((2 : ℝ) ^ 2) := by rw [Real.logb_pow]; norm_num
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by
      have : (4 : ℝ) ≤ Fintype.card AB * Fintype.card BC * Fintype.card AC := by
        exact_mod_cast product
      linarith)

end WorkedExample

/-! ## A sum of networks can have larger rank than each term -/

section SumExample

/-- The local map at each site of a network with all edges of dimension one whose
contraction is `e_l ⊗ e_l ⊗ e_l`, where `l` is one of two labels. -/
def oneLabelMap (l : Fin 2) : Matrix (Fin 2) (Fin 1 × Fin 1) K :=
  fun i _ => if i = l then 1 else 0

/-- The one-label network contracts to `e_l ⊗ e_l ⊗ e_l`, in coordinates. -/
theorem contract_oneLabel (l : Fin 2) :
    contract (oneLabelMap (K := K) l) (oneLabelMap l) (oneLabelMap l) =
      fun i j k => (Pi.single l 1 : Fin 2 → K) i * (Pi.single l 1 : Fin 2 → K) j *
        (Pi.single l 1 : Fin 2 → K) k := by
  funext i j k
  simp [contract, oneLabelMap, Pi.single_apply]

/-- Each one-label network has flattening rank one: the cut bound gives at most
one, and the entry at `(l, (l, l))` is a `1 × 1` identity submatrix. -/
theorem rank_oneLabel (l : Fin 2) :
    (flattenA (contract (oneLabelMap (K := K) l) (oneLabelMap l) (oneLabelMap l))).rank = 1 := by
  apply le_antisymm
  · simpa using rank_flattenA_contract_le
      (oneLabelMap (K := K) l) (oneLabelMap l) (oneLabelMap l)
  · have entry : (flattenA (contract (oneLabelMap (K := K) l) (oneLabelMap l)
        (oneLabelMap l))).submatrix (fun _ : Fin 1 => l) (fun _ : Fin 1 => (l, l)) = 1 := by
      ext i j
      simp [flattenA, contract, oneLabelMap, Matrix.one_apply, Subsingleton.elim i j]
    have bound := Matrix.rank_submatrix_le (flattenA (contract (oneLabelMap (K := K) l)
      (oneLabelMap l) (oneLabelMap l))) (fun _ : Fin 1 => l) (fun _ : Fin 1 => (l, l))
    rwa [entry, Matrix.rank_one, Fintype.card_fin] at bound

/-- The shared-label tensor for two labels is the sum of `e_l ⊗ e_l ⊗ e_l` over both
labels `l`. Each term is the contraction of a network with edges of dimension one
and has flattening rank one, but the flattening of the sum has rank two. -/
theorem sum_rank_larger :
    (fun i j k => contract (oneLabelMap (K := K) 0) (oneLabelMap 0) (oneLabelMap 0) i j k +
        contract (oneLabelMap (K := K) 1) (oneLabelMap 1) (oneLabelMap 1) i j k) =
      sharedLabel 2 ∧
    (∀ l : Fin 2, contract (oneLabelMap (K := K) l) (oneLabelMap l) (oneLabelMap l) =
      fun i j k => (Pi.single l 1 : Fin 2 → K) i * (Pi.single l 1 : Fin 2 → K) j *
        (Pi.single l 1 : Fin 2 → K) k) ∧
    (∀ l : Fin 2, (flattenA (contract (oneLabelMap (K := K) l) (oneLabelMap l)
      (oneLabelMap l))).rank = 1) ∧
    (flattenA (sharedLabel (K := K) 2)).rank = 2 := by
  refine ⟨?_, contract_oneLabel, rank_oneLabel, rank_flattenA_sharedLabel 2⟩
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [contract, oneLabelMap, sharedLabel]

end SumExample

/-! ## Two kinds of error -/

/-- Changing the real number `1` by `2⁻²⁰` makes an error below one millionth.
Changing it by `2²⁰` makes an error above one million, but that error is an integer
divisible by `2²⁰`. -/
theorem two_kinds_of_error :
    |((1 : ℝ) + (2 ^ 20)⁻¹) - 1| < 1 / 10 ^ 6 ∧
      (10 : ℝ) ^ 6 < |((1 : ℝ) + 2 ^ 20) - 1| ∧
      ∃ n : ℤ, ((1 : ℝ) + 2 ^ 20) - 1 = n ∧ 2 ^ 20 ∣ n := by
  refine ⟨?_, ?_, 2 ^ 20, by norm_num, dvd_rfl⟩
  · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    norm_num
  · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    norm_num

/-! ## Exercises -/

section Exercises

variable {A B C AB AC BC : Type} [Fintype AB] [Fintype AC] [Fintype BC]

/-- Edges of dimension one carry nothing: the tensor is a product. -/
theorem trivial_edges (a : Matrix A (Fin 1 × Fin 1) K)
    (b : Matrix B (Fin 1 × Fin 1) K) (c : Matrix C (Fin 1 × Fin 1) K)
    (i : A) (j : B) (k : C) :
    contract a b c i j k = a i (0, 0) * b j (0, 0) * c k (0, 0) := by
  simp [contract]

/-- With `AC` and `BC` of dimension one, contraction is multiplication of
matrices. Here is a numerical case, with the rank of its flattening at `A`. -/
theorem numerical_contraction :
    let a : Matrix (Fin 2) (Fin 2 × Fin 1) ℚ := fun i e => !![1, 2; 3, 4] i e.1
    let b : Matrix (Fin 2) (Fin 2 × Fin 1) ℚ := fun j e => !![0, 1; 1, -1] j e.1
    let c : Matrix (Fin 1) (Fin 1 × Fin 1) ℚ := fun _ _ => 1
    (∀ i j, contract a b c i j 0 = !![2, -1; 4, -1] i j) ∧
      (flattenA (contract a b c)).rank = 2 := by
  intro a b c
  have entries : ∀ i j, contract a b c i j 0 = !![2, -1; 4, -1] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a, b, c, contract, Fin.sum_univ_two]
  refine ⟨entries, le_antisymm ?_ ?_⟩
  · simpa using Matrix.rank_le_card_height (flattenA (contract a b c))
  · have square : (flattenA (contract a b c)).submatrix id (fun j => (j, (0 : Fin 1))) =
        !![2, -1; 4, -1] := by
      ext i j
      exact entries i j
    have full : (!![2, -1; 4, -1] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
      rw [Matrix.rank_of_isUnit]
      · simp
      · rw [Matrix.isUnit_iff_isUnit_det]
        norm_num [Matrix.det_fin_two_of]
    have bound := Matrix.rank_submatrix_le (flattenA (contract a b c)) id
      (fun j => (j, (0 : Fin 1)))
    rwa [square, full] at bound

/-- A column of the shared-label flattening with two different labels is zero. -/
theorem mixed_column_zero (q : ℕ) (i j k : Fin q) (hjk : j ≠ k) :
    flattenA (sharedLabel (K := K) q) i (j, k) = 0 :=
  ite_eq_right fun h => hjk h.2

/-- The tensor whose coefficients are all one has flattening rank one. -/
theorem all_ones_rank (q : ℕ) (hq : 1 ≤ q) :
    (flattenA (fun _ _ _ : Fin q => (1 : K))).rank = 1 := by
  apply le_antisymm
  -- The flattening is a column of ones times a row of ones.
  · have factor : flattenA (fun _ _ _ : Fin q => (1 : K)) =
        (Matrix.of fun _ _ => 1 : Matrix (Fin q) (Fin 1) K) *
          (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin q × Fin q) K) := by
      ext i jk
      simp [flattenA, Matrix.mul_apply]
    rw [factor]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa using Matrix.rank_le_card_width (Matrix.of fun _ _ => 1 : Matrix (Fin q) (Fin 1) K))
  -- It contains the `1 × 1` identity matrix.
  · let o : Fin q := ⟨0, hq⟩
    have one : (flattenA (fun _ _ _ : Fin q => (1 : K))).submatrix
        (fun _ : Fin 1 => o) (fun _ : Fin 1 => (o, o)) = 1 := by
      ext x y
      simp [flattenA, Matrix.one_apply, Subsingleton.elim x y]
    have bound := Matrix.rank_submatrix_le
      (flattenA (fun _ _ _ : Fin q => (1 : K))) (fun _ : Fin 1 => o) (fun _ : Fin 1 => (o, o))
    rw [one, Matrix.rank_one, Fintype.card_fin] at bound
    exact bound

/-- Dimensions two, two, two pass all three cut inequalities for `q = 3`. -/
theorem two_two_two_cuts : 3 ≤ 2 * 2 ∧ 3 ≤ 2 * 2 ∧ 3 ≤ 2 * 2 := by norm_num

/-- They would cost less than the path network, because `2³ < 3²`. -/
theorem two_two_two_cheaper :
    Real.logb 2 2 + Real.logb 2 2 + Real.logb 2 2 < 2 * Real.logb 2 3 := by
  have h : Real.logb 2 ((2 : ℝ) ^ 3) < Real.logb 2 ((3 : ℝ) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow] at h
  push_cast at h
  linarith

/-- The two parts together. -/
theorem two_two_two :
    (3 ≤ 2 * 2 ∧ 3 ≤ 2 * 2 ∧ 3 ≤ 2 * 2) ∧
      Real.logb 2 2 + Real.logb 2 2 + Real.logb 2 2 < 2 * Real.logb 2 3 :=
  ⟨two_two_two_cuts, two_two_two_cheaper⟩

/-- Dimensions three, one, two cannot share three labels, although their
product is six: the cut at `C` is too small. The product bound `27 ≤ 36` holds,
so multiplying the cuts loses this information. The cut at `B` only bounds the
flattening rank there by `3 · 2`, which is twice the rank `q = 3` that is needed.
This slack hides the failure at `C`. -/
theorem three_one_two_fails (a : Matrix (Fin 3) (Fin 3 × Fin 1) K)
    (b : Matrix (Fin 3) (Fin 3 × Fin 2) K) (c : Matrix (Fin 3) (Fin 1 × Fin 2) K) :
    contract a b c ≠ sharedLabel 3 ∧ 3 ^ 3 ≤ (3 * 2 * 1) ^ 2 ∧
      (flattenB (contract a b c)).rank ≤ 3 * 2 ∧ 3 * 2 = 2 * 3 := by
  refine ⟨fun h => ?_, by norm_num, by simpa using rank_flattenB_contract_le a b c, by norm_num⟩
  have bound := sharedLabel_cut_bound_C h
  simp at bound

/-- A path with `A` in the middle works equally well. -/
theorem path_through_A (q : ℕ) :
    contract (fun i e => if e.1 = i ∧ e.2 = i then 1 else 0 : Matrix (Fin q) (Fin q × Fin q) K)
      (fun j e => if j = e.1 then 1 else 0 : Matrix (Fin q) (Fin q × Fin 1) K)
      (fun k e => if k = e.1 then 1 else 0 : Matrix (Fin q) (Fin q × Fin 1) K) =
        sharedLabel q := by
  funext i j k
  simp only [contract, sharedLabel, Fin.sum_univ_one]
  simp [ite_and, eq_comm]
  split_ifs <;> simp_all

/-- A linear map applied at `A` multiplies the flattening on the left, so it
cannot increase the rank. -/
theorem local_map_rank {A' : Type} [Fintype A] [Fintype B] [Fintype C]
    (M : Matrix A' A K) (T : A → B → C → K) :
    (flattenA (fun i j k => ∑ l, M i l * T l j k)).rank ≤ (flattenA T).rank := by
  have factor : flattenA (fun i j k => ∑ l, M i l * T l j k) = M * flattenA T := by
    ext i jk
    simp [flattenA, Matrix.mul_apply]
  rw [factor]
  exact Matrix.rank_mul_le_right _ _

/-- The columns of `M + N` lie in the sum of the two column spaces, so the rank
of a sum is at most the sum of the ranks. -/
theorem rank_add_le {m n : Type} [Finite m] [Fintype n] (M N : Matrix m n K) :
    (M + N).rank ≤ M.rank + N.rank := by
  have columns : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono columns).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Adding the tensors of two networks adds their cut bounds. -/
theorem sum_of_two_networks {AB' AC' BC' : Type} [Fintype AB'] [Fintype AC'] [Fintype BC']
    {q : ℕ} (a : Matrix (Fin q) (AB × AC) K) (b : Matrix (Fin q) (AB × BC) K)
    (c : Matrix (Fin q) (AC × BC) K) (a' : Matrix (Fin q) (AB' × AC') K)
    (b' : Matrix (Fin q) (AB' × BC') K) (c' : Matrix (Fin q) (AC' × BC') K)
    (h : (fun i j k => contract a b c i j k + contract a' b' c' i j k) = sharedLabel q) :
    q ≤ Fintype.card AB * Fintype.card AC + Fintype.card AB' * Fintype.card AC' := by
  have split : flattenA (sharedLabel (K := K) q) =
      flattenA (contract a b c) + flattenA (contract a' b' c') := by
    rw [← h]; rfl
  calc q = (flattenA (sharedLabel (K := K) q)).rank := (rank_flattenA_sharedLabel q).symm
    _ ≤ (flattenA (contract a b c)).rank + (flattenA (contract a' b' c')).rank := by
        rw [split]; exact rank_add_le _ _
    _ ≤ _ := Nat.add_le_add (rank_flattenA_contract_le a b c)
        (rank_flattenA_contract_le a' b' c')

/-- A bound `q ≤ m n` between whole numbers, after taking logarithms. -/
theorem logb_le_add {q m n : ℕ} (hq : 1 ≤ q) (h : q ≤ m * n) :
    Real.logb 2 q ≤ Real.logb 2 m + Real.logb 2 n := by
  have hm : (m : ℝ) ≠ 0 := by
    rintro zero
    have : m = 0 := by exact_mod_cast zero
    subst this; omega
  have hn : (n : ℝ) ≠ 0 := by
    rintro zero
    have : n = 0 := by exact_mod_cast zero
    subst this; omega
  rw [← Real.logb_mul hm hn]
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq) (by exact_mod_cast h)

/-- **Half the perimeter.** When the sides of the triangle have lengths `x`
(for `AB`), `y` (for `AC`) and `z` (for `BC`), every exact network costs at
least half the perimeter times `log₂ q`. The three cut bounds are weighted by
the nonnegative numbers given by the triangle inequalities. -/
theorem half_perimeter {q : ℕ} (hq : 1 ≤ q) {a : Matrix (Fin q) (AB × AC) K}
    {b : Matrix (Fin q) (AB × BC) K} {c : Matrix (Fin q) (AC × BC) K}
    (h : contract a b c = sharedLabel q) (x y z : ℝ)
    (hx : x ≤ y + z) (hy : y ≤ x + z) (hz : z ≤ x + y) :
    (x + y + z) / 2 * Real.logb 2 q ≤
      x * Real.logb 2 (Fintype.card AB) + y * Real.logb 2 (Fintype.card AC) +
        z * Real.logb 2 (Fintype.card BC) := by
  have cutA := mul_le_mul_of_nonneg_left (logb_le_add hq (sharedLabel_cut_bound_A h))
    (show 0 ≤ (x + y - z) / 2 by linarith)
  have cutB := mul_le_mul_of_nonneg_left (logb_le_add hq (sharedLabel_cut_bound_B h))
    (show 0 ≤ (x + z - y) / 2 by linarith)
  have cutC := mul_le_mul_of_nonneg_left (logb_le_add hq (sharedLabel_cut_bound_C h))
    (show 0 ≤ (y + z - x) / 2 by linarith)
  linarith

/-- An arbitrarily small nonzero change can raise the rank from one to two. -/
theorem small_change_rank (ε : ℝ) (hε : ε ≠ 0) :
    (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 ∧
      (Matrix.diagonal ![1, ε] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  constructor
  · rw [Matrix.rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · rfl
    · simp at hi
  · rw [Matrix.rank_of_isUnit]
    · simp
    · rw [Matrix.isUnit_iff_isUnit_det]
      simp [Matrix.det_diagonal, hε]

/-! ### Small errors in every entry -/

/-- If every entry of `T` is within `1/q` of the shared-label tensor, then the
flattening at `A` still has rank at least `q`. The columns with two equal labels
form a matrix in which each diagonal entry outweighs the rest of its row. -/
theorem close_rank {q : ℕ} (T : Fin q → Fin q → Fin q → ℝ)
    (h : ∀ i j k, |T i j k - sharedLabel q i j k| < 1 / q) :
    q ≤ (flattenA T).rank := by
  let M : Matrix (Fin q) (Fin q) ℝ := (flattenA T).submatrix id (fun l => (l, l))
  have dominant : ∀ i, ∑ l ∈ Finset.univ.erase i, ‖M i l‖ < ‖M i i‖ := by
    intro i
    have hq : (0 : ℝ) < q := by exact_mod_cast i.pos
    have off : ∑ l ∈ Finset.univ.erase i, ‖M i l‖ ≤ ((q : ℝ) - 1) * (1 / q) := by
      calc ∑ l ∈ Finset.univ.erase i, ‖M i l‖
          ≤ ∑ _l ∈ Finset.univ.erase i, (1 / q : ℝ) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have ne : i ≠ l := (Finset.ne_of_mem_erase hl).symm
            have small := h i l l
            simp only [sharedLabel, ne, false_and, ite_false, sub_zero] at small
            exact small.le
        _ = ((q : ℝ) - 1) * (1 / q) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
    have diagonal : 1 - 1 / (q : ℝ) < ‖M i i‖ := by
      have small := h i i i
      simp only [sharedLabel, and_self, ite_true] at small
      have lower := (abs_lt.mp small).1
      calc 1 - 1 / (q : ℝ) < T i i i := by linarith
        _ ≤ ‖M i i‖ := le_abs_self _
    have equal : ((q : ℝ) - 1) * (1 / q) = 1 - 1 / q := by field_simp
    linarith
  have full : M.rank = q := by
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr
      (det_ne_zero_of_sum_row_lt_diag dominant).isUnit), Fintype.card_fin]
  have bound := Matrix.rank_submatrix_le (flattenA T) id (fun l => (l, l))
  exact full.symm.le.trans bound

/-- A network whose tensor is that close costs at least `(3/2) log₂ q` too. -/
theorem close_cost {q : ℕ} (hq : 1 ≤ q) (a : Matrix (Fin q) (AB × AC) ℝ)
    (b : Matrix (Fin q) (AB × BC) ℝ) (c : Matrix (Fin q) (AC × BC) ℝ)
    (h : ∀ i j k, |contract a b c i j k - sharedLabel q i j k| < 1 / q) :
    (3 / 2 : ℝ) * Real.logb 2 q ≤ Real.logb 2 (Fintype.card AB) +
      Real.logb 2 (Fintype.card BC) + Real.logb 2 (Fintype.card AC) := by
  have cutA := (close_rank _ h).trans (rank_flattenA_contract_le a b c)
  -- The hypothesis treats the three sites alike, so the other cuts follow.
  have cutB : q ≤ Fintype.card AB * Fintype.card BC := by
    refine (close_rank (fun j i k => contract a b c i j k) fun j i k => ?_).trans
      (rank_flattenB_contract_le a b c)
    have same : sharedLabel (K := ℝ) q j i k = sharedLabel q i j k :=
      if_congr (by grind) rfl rfl
    rw [same]; exact h i j k
  have cutC : q ≤ Fintype.card AC * Fintype.card BC := by
    refine (close_rank (fun k i j => contract a b c i j k) fun k i j => ?_).trans
      (rank_flattenC_contract_le a b c)
    have same : sharedLabel (K := ℝ) q k i j = sharedLabel q i j k :=
      if_congr (by grind) rfl rfl
    rw [same]; exact h i j k
  linarith [logb_le_add hq cutA, logb_le_add hq cutB, logb_le_add hq cutC]

/-- The two parts together. -/
theorem close_network {q : ℕ} (hq : 1 ≤ q) (a : Matrix (Fin q) (AB × AC) ℝ)
    (b : Matrix (Fin q) (AB × BC) ℝ) (c : Matrix (Fin q) (AC × BC) ℝ)
    (h : ∀ i j k, |contract a b c i j k - sharedLabel q i j k| < 1 / q) :
    q ≤ (flattenA (contract a b c)).rank ∧
      (3 / 2 : ℝ) * Real.logb 2 q ≤ Real.logb 2 (Fintype.card AB) +
        Real.logb 2 (Fintype.card BC) + Real.logb 2 (Fintype.card AC) :=
  ⟨close_rank _ h, close_cost hq a b c h⟩

end Exercises

end ATG.Exercises.ExactNetwork
