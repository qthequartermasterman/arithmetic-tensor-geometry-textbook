import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact three-site networks for the shared-label tensor

There are three sites `A`, `B`, `C`, joined in pairs by three edges. Each edge
carries a finite set of labels (`AB`, `AC`, `BC`); the *dimension* of the edge is
the number of labels. Each site has a local linear map, written as a matrix from
the labels on its two incident edges to the site's own basis. Contracting the
network means summing over the three edge labels.

The target is the shared-label tensor `Σᵢ eᵢ ⊗ eᵢ ⊗ eᵢ` on `Fin q`. The argument is:

1. Group the sites as one against the other two. The flattening of a network
   factors through the labels on the two edges crossing this cut, so its rank
   is at most the product of those two dimensions.
2. Every one-against-two flattening of the shared-label tensor has rank `q`.
3. Multiply the three inequalities: `q³ ≤ (d_AB · d_BC · d_AC)²`.
4. Take base-2 logarithms to bound the cost of the unit triangle below.
5. A path network with edge dimensions `q`, `q`, `1` realizes the tensor at
   cost `2 log₂ q`.

The lower bound is `(3/2) log₂ q`. Nothing here says that a network attains it.
Sums of networks and approximate realizations are not covered.
-/

open scoped BigOperators

namespace ATG.Tensor.ExactNetwork

/-! ## Tensors, networks and flattenings -/

section Network

variable {K A B C AB AC BC : Type} [Field K]

/-- Contract a three-site network into a tensor, given in coordinates: the
coefficient at `(i, j, k)` is the sum over the labels `x`, `y`, `z` on the edges
`AB`, `AC`, `BC` of the product of the three local coefficients. -/
def contract [Fintype AB] [Fintype AC] [Fintype BC]
    (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) : A → B → C → K :=
  fun i j k => ∑ x : AB, ∑ y : AC, ∑ z : BC, a i (x, y) * b j (x, z) * c k (y, z)

/-- The matrix of a three-site tensor with site `A` against sites `B` and `C`. -/
def flattenA (T : A → B → C → K) : Matrix A (B × C) K :=
  fun i jk => T i jk.1 jk.2

/-- The matrix of a three-site tensor with site `B` against sites `A` and `C`. -/
def flattenB (T : A → B → C → K) : Matrix B (A × C) K :=
  fun j ik => T ik.1 j ik.2

/-- The matrix of a three-site tensor with site `C` against sites `A` and `B`. -/
def flattenC (T : A → B → C → K) : Matrix C (A × B) K :=
  fun k ij => T ij.1 ij.2 k

/-! ## The cut bound -/

section CutBound

variable [Fintype AB] [Fintype AC] [Fintype BC]

/-- The part of the network on the far side of the cut around `A`: contract the
edge `BC` while keeping the labels on the two cut edges `AB` and `AC` open. -/
def farSideContraction (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    Matrix (AB × AC) (B × C) K :=
  fun crossing jk => ∑ z : BC, b jk.1 (crossing.1, z) * c jk.2 (crossing.2, z)

/-- Grouping the sum by the labels that cross the cut writes the flattening as
a matrix product: the local map at `A` after the far side. -/
theorem flattenA_contract_eq_mul (a : Matrix A (AB × AC) K)
    (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    flattenA (contract a b c) = a * farSideContraction b c := by
  ext i jk
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [flattenA, contract, farSideContraction, Finset.mul_sum, mul_assoc]

variable [Fintype B] [Fintype C]

/-- **Cut bound at `A`.** The flattening factors through the space indexed by
the pairs of labels on `AB` and `AC`, so its rank is at most `|AB| · |AC|`. -/
theorem rank_flattenA_contract_le (a : Matrix A (AB × AC) K)
    (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    (flattenA (contract a b c)).rank ≤ Fintype.card AB * Fintype.card AC := by
  rw [flattenA_contract_eq_mul, ← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left a (farSideContraction b c)).trans
    (Matrix.rank_le_card_width a)

end CutBound

/-! ## The other two cuts, by renaming the sites

Instead of repeating the argument, we redraw the same network with `B` or `C`
in the first position. A local map whose two incident edges are now listed in the
other order has its two column labels swapped (`Matrix.submatrix _ id Prod.swap`).
-/

section Reindex

variable [Fintype AB] [Fintype AC] [Fintype BC]

/-- Redrawing the network with `B` first flattens to the same matrix as
flattening the original network at `B`. -/
theorem flattenB_contract_eq (a : Matrix A (AB × AC) K)
    (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    flattenB (contract a b c) =
      flattenA (contract b a (c.submatrix id Prod.swap)) := by
  ext j ik
  simp only [flattenA, flattenB, contract, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Factoring through the cut at `B`.** Apply the factorization at `A` to the
redrawn network, then undo the swap in `c`. -/
theorem flattenB_contract_eq_mul (a : Matrix A (AB × AC) K)
    (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    flattenB (contract a b c) =
      b * (Matrix.of fun crossing ik =>
        ∑ y : AC, a ik.1 (crossing.1, y) * c ik.2 (y, crossing.2) :
          Matrix (AB × BC) (A × C) K) := by
  rw [flattenB_contract_eq, flattenA_contract_eq_mul]
  rfl

/-- Redrawing the network with `C` first flattens to the same matrix as
flattening the original network at `C`. -/
theorem flattenC_contract_eq (a : Matrix A (AB × AC) K)
    (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K) :
    flattenC (contract a b c) =
      flattenA (contract c (a.submatrix id Prod.swap) (b.submatrix id Prod.swap)) := by
  ext k ij
  simp only [flattenA, flattenC, contract, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk]
  -- The original order of summation is `x, y, z`; the redrawn one is `y, z, x`.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Cut bound at `B`**: the edges crossing the cut are `AB` and `BC`. -/
theorem rank_flattenB_contract_le [Fintype A] [Fintype C]
    (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) :
    (flattenB (contract a b c)).rank ≤ Fintype.card AB * Fintype.card BC := by
  rw [flattenB_contract_eq]
  exact rank_flattenA_contract_le _ _ _

/-- **Cut bound at `C`**: the edges crossing the cut are `AC` and `BC`. -/
theorem rank_flattenC_contract_le [Fintype A] [Fintype B]
    (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) :
    (flattenC (contract a b c)).rank ≤ Fintype.card AC * Fintype.card BC := by
  rw [flattenC_contract_eq]
  exact rank_flattenA_contract_le _ _ _

end Reindex

end Network

/-! ## The shared-label tensor -/

section SharedLabel

variable {K : Type} [Field K]

/-- The shared-label tensor in coordinates: the coefficient is `1` when all
three sites carry the same label and `0` otherwise. -/
def sharedLabel (q : ℕ) : Fin q → Fin q → Fin q → K :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- The coordinate definition is the familiar sum `Σₗ eₗ ⊗ eₗ ⊗ eₗ`. -/
theorem sharedLabel_eq_sum (q : ℕ) (i j k : Fin q) :
    sharedLabel (K := K) q i j k =
      ∑ l : Fin q, (Pi.single l 1 : Fin q → K) i * (Pi.single l 1 : Fin q → K) j *
        (Pi.single l 1 : Fin q → K) k := by
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp [sharedLabel, Pi.single_apply]
    · simp [sharedLabel, Pi.single_apply, hik]
  -- If `i ≠ j`, no single index `l` can equal both.
  · simp only [sharedLabel, Pi.single_apply, hij, false_and, ite_false]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs <;> simp_all

/-- The flattening at `A` has rank `q`. It has only `q` rows, and the columns
whose two labels agree form a `q × q` identity matrix. -/
theorem rank_flattenA_sharedLabel (q : ℕ) :
    (flattenA (sharedLabel (K := K) q)).rank = q := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (flattenA (sharedLabel (K := K) q))
  · have identity :
        (flattenA (sharedLabel (K := K) q)).submatrix id (fun l => (l, l)) = 1 := by
      ext i l
      simp [flattenA, sharedLabel, Matrix.one_apply]
    have bound := Matrix.rank_submatrix_le
      (flattenA (sharedLabel (K := K) q)) id (fun l => (l, l))
    rw [identity, Matrix.rank_one, Fintype.card_fin] at bound
    exact bound

/-- The flattening for two labels, with columns in the order `(1,1)`, `(1,2)`,
`(2,1)`, `(2,2)` of the text (labels start at `0` here), and its rank. -/
theorem flattenA_sharedLabel_two :
    (flattenA (sharedLabel (K := K) 2)).submatrix id ![(0, 0), (0, 1), (1, 0), (1, 1)] =
        !![1, 0, 0, 0; 0, 0, 0, 1] ∧
      (flattenA (sharedLabel (K := K) 2)).rank = 2 := by
  refine ⟨?_, rank_flattenA_sharedLabel 2⟩
  ext i l
  fin_cases i <;> fin_cases l <;> simp [flattenA, sharedLabel]

/-- By symmetry of the tensor, the flattening at `B` is the same matrix. -/
theorem rank_flattenB_sharedLabel (q : ℕ) :
    (flattenB (sharedLabel (K := K) q)).rank = q := by
  have same : flattenB (sharedLabel (K := K) q) = flattenA (sharedLabel q) := by
    ext j ik
    exact if_congr (by grind) rfl rfl
  rw [same, rank_flattenA_sharedLabel]

/-- By symmetry of the tensor, the flattening at `C` is the same matrix. -/
theorem rank_flattenC_sharedLabel (q : ℕ) :
    (flattenC (sharedLabel (K := K) q)).rank = q := by
  have same : flattenC (sharedLabel (K := K) q) = flattenA (sharedLabel q) := by
    ext k ij
    exact if_congr (by grind) rfl rfl
  rw [same, rank_flattenA_sharedLabel]

/-! ## Lower bounds for every exact realization

The hypothesis `contract a b c = sharedLabel q` says that the network with local
maps `a`, `b`, `c` realizes the shared-label tensor exactly.
-/

section Realization

variable {AB AC BC : Type} [Fintype AB] [Fintype AC] [Fintype BC]
  {q : ℕ} {a : Matrix (Fin q) (AB × AC) K} {b : Matrix (Fin q) (AB × BC) K}
  {c : Matrix (Fin q) (AC × BC) K}

/-- An exact realization needs `q ≤ |AB| · |AC|`. -/
theorem sharedLabel_cut_bound_A (h : contract a b c = sharedLabel q) :
    q ≤ Fintype.card AB * Fintype.card AC := by
  have bound := rank_flattenA_contract_le a b c
  rwa [h, rank_flattenA_sharedLabel] at bound

/-- An exact realization needs `q ≤ |AB| · |BC|`. -/
theorem sharedLabel_cut_bound_B (h : contract a b c = sharedLabel q) :
    q ≤ Fintype.card AB * Fintype.card BC := by
  have bound := rank_flattenB_contract_le a b c
  rwa [h, rank_flattenB_sharedLabel] at bound

/-- An exact realization needs `q ≤ |AC| · |BC|`. -/
theorem sharedLabel_cut_bound_C (h : contract a b c = sharedLabel q) :
    q ≤ Fintype.card AC * Fintype.card BC := by
  have bound := rank_flattenC_contract_le a b c
  rwa [h, rank_flattenC_sharedLabel] at bound

/-- Multiplying the three cut bounds uses every edge dimension exactly twice. -/
theorem sharedLabel_cube_le_sq (h : contract a b c = sharedLabel q) :
    q ^ 3 ≤ (Fintype.card AB * Fintype.card BC * Fintype.card AC) ^ 2 := by
  calc q ^ 3 = q * q * q := by ring
    _ ≤ (Fintype.card AB * Fintype.card AC) * (Fintype.card AB * Fintype.card BC) *
          (Fintype.card AC * Fintype.card BC) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (sharedLabel_cut_bound_A h) (sharedLabel_cut_bound_B h))
          (sharedLabel_cut_bound_C h)
    _ = (Fintype.card AB * Fintype.card BC * Fintype.card AC) ^ 2 := by ring

/-- **Cost lower bound** on the unit triangle: an edge of dimension `d` and
length one costs `log₂ d`, and every exact realization costs at least
`(3/2) log₂ q`. Positivity of the edge dimensions is a consequence of `1 ≤ q`,
not an extra assumption. -/
theorem sharedLabel_cost_lower_bound (hq : 1 ≤ q)
    (h : contract a b c = sharedLabel q) :
    (3 / 2 : ℝ) * Real.logb 2 q ≤
      Real.logb 2 (Fintype.card AB) + Real.logb 2 (Fintype.card BC) +
        Real.logb 2 (Fintype.card AC) := by
  have hAB : Fintype.card AB ≠ 0 := by
    intro zero
    have bound := sharedLabel_cut_bound_A h
    rw [zero, Nat.zero_mul] at bound
    omega
  have hBC : Fintype.card BC ≠ 0 := by
    intro zero
    have bound := sharedLabel_cut_bound_B h
    rw [zero, Nat.mul_zero] at bound
    omega
  have hAC : Fintype.card AC ≠ 0 := by
    intro zero
    have bound := sharedLabel_cut_bound_C h
    rw [zero, Nat.zero_mul] at bound
    omega
  have hAB' : (Fintype.card AB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAB
  have hBC' : (Fintype.card BC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBC
  have hAC' : (Fintype.card AC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAC
  have cube : (q : ℝ) ^ 3 ≤
      ((Fintype.card AB : ℝ) * Fintype.card BC * Fintype.card AC) ^ 2 := by
    exact_mod_cast sharedLabel_cube_le_sq h
  have positive : (0 : ℝ) < (q : ℝ) ^ 3 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have logs := Real.logb_le_logb_of_le (b := 2) (by norm_num) positive cube
  rw [Real.logb_pow, Real.logb_pow, Real.logb_mul (mul_ne_zero hAB' hBC') hAC',
    Real.logb_mul hAB' hBC'] at logs
  push_cast at logs
  linarith

/-- An exact realization saves at most a quarter of the path's cost `2 log₂ q`. -/
theorem path_saving_le_quarter (hq : 1 ≤ q) (h : contract a b c = sharedLabel q) :
    2 * Real.logb 2 q -
        (Real.logb 2 (Fintype.card AB) + Real.logb 2 (Fintype.card BC) +
          Real.logb 2 (Fintype.card AC)) ≤
      (1 / 4 : ℝ) * (2 * Real.logb 2 q) := by
  linarith [sharedLabel_cost_lower_bound hq h]

end Realization

/-! ## The path network

Use the edges `AB` and `BC`, each of dimension `q`, and give the edge `AC`
dimension one, so that it carries no information. The middle site `B` copies its
label onto both of its edges; the end sites read the label on their edge.
-/

/-- Local map at the end site `A`: read the label on the edge `AB`. -/
def pathMapA (q : ℕ) : Matrix (Fin q) (Fin q × Fin 1) K :=
  fun i edges => if i = edges.1 then 1 else 0

/-- Local map at the middle site `B`: its label `j` is copied to both edges. -/
def pathMapB (q : ℕ) : Matrix (Fin q) (Fin q × Fin q) K :=
  fun j edges => if edges.1 = j ∧ edges.2 = j then 1 else 0

/-- Local map at the end site `C`: read the label on the edge `BC`. -/
def pathMapC (q : ℕ) : Matrix (Fin q) (Fin 1 × Fin q) K :=
  fun k edges => if k = edges.2 then 1 else 0

/-- The path network realizes the shared-label tensor exactly. -/
theorem pathNetwork_realizes (q : ℕ) :
    contract (pathMapA q) (pathMapB q) (pathMapC q) = sharedLabel (K := K) q := by
  funext i j k
  -- Only the term with `x = z = j` survives the sum over edge labels.
  simp only [contract, pathMapA, pathMapB, pathMapC, sharedLabel, Fin.sum_univ_one]
  simp [ite_and, eq_comm]
  split_ifs <;> rfl

/-- The path network costs `2 log₂ q` on the unit triangle; the edge of
dimension one costs nothing. The three terms are the edges `AB`, `BC`, `AC`. -/
theorem pathNetwork_cost (q : ℕ) :
    Real.logb 2 (Fintype.card (Fin q)) + Real.logb 2 (Fintype.card (Fin q)) +
        Real.logb 2 (Fintype.card (Fin 1)) = 2 * Real.logb 2 q := by
  simp [two_mul]

end SharedLabel

end ATG.Tensor.ExactNetwork
