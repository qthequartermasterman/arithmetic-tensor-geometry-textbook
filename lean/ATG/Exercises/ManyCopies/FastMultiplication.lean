import ATG.Exercises.ManyCopies
import ATG.Tensor.ManyCopies.FastMultiplication
import Mathlib.Data.Matrix.Composition

/-!
# Exercise solutions for chapter 4: fast multiplication

These are the exercises of the optional last section, in the order of the book. Each proof
follows the written solution. No exercise requires a reader to use Lean.

`matrixMultiplication_rank_lower` in
`lean/OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Arithmetic/RankExponent.lean` of
openai/math (Apache-2.0, revision `25d68c071b4859f800ddbe07a3d51f37830104d2`) also finds an
identity matrix inside a flattening to prove the bound `n²`, over the complex numbers.
`multiplication_rank` uses this idea at the first site. No code is copied.
-/

open scoped BigOperators
open Filter Topology

namespace ATG.Exercises.ManyCopies

open ATG.Tensor.ExactNetwork ATG.Tensor.ManyCopies

variable {K : Type} [Field K]

/-- **Eight by eight matrices.** The method uses `7³ = 343` multiplications, the definition
`8³ = 512`. -/
theorem eight_by_eight (X Y : Matrix (Index 3) (Index 3) K) :
    (strassen 3 X Y).products.length = 343 ∧ Fintype.card (Index 3) ^ 3 = 512 := by
  rw [strassen_products, card_index]
  norm_num

/-- **All operations for four by four matrices.** They are `7 · 49 - 6 · 16 = 247`, against
`64 + 48 = 112` for the ordinary method. -/
theorem four_total (X Y : Matrix (Index 2) (Index 2) K) :
    (strassen 2 X Y).operations = 247 ∧ 7 * 49 - 6 * 16 = 247 ∧
      4 ^ 2 * 4 = 64 ∧ 4 ^ 2 * (4 - 1) = 48 ∧ ordinaryCount 4 = 112 := by
  rw [strassen_operations]
  decide

/-- **The order matters.** The sum `p₂ + p₄` needs no exchange of factors. For the two matrix
units below, `ab ≠ ba`, and `(a + b)(a - b) = a² - ab + ba - b²` is not `a² - b²`. -/
theorem order_matters :
    (∀ {R : Type} [Ring R] (c d e g : R), (c + d) * e + d * (g - e) = c * e + d * g) ∧
    (∀ {R : Type} [Ring R] (a b : R), (a + b) * (a - b) = a * a - a * b + b * a - b * b) ∧
    ∃ a b : Matrix (Fin 2) (Fin 2) K, a = !![0, 1; 0, 0] ∧ b = !![0, 0; 1, 0] ∧
      a * b = !![1, 0; 0, 0] ∧ b * a = !![0, 0; 0, 1] ∧ (a + b) * (a - b) ≠ a * a - b * b := by
  have expand : ∀ {R : Type} [Ring R] (a b : R),
      (a + b) * (a - b) = a * a - a * b + b * a - b * b := by
    intro R _ a b
    noncomm_ring
  refine ⟨?_, expand, _, _, rfl, rfl, ?_, ?_, ?_⟩
  · intro R _ c d e g
    noncomm_ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro equal
    have entry := congrFun (congrFun equal 0) 0
    simp at entry

/-- **Filling up.** The next power of two after `5` is `8`, so the method counts `343`
multiplications. The definition needs only `125`. -/
theorem padding :
    IsLeast {k : ℕ | 5 ≤ 2 ^ k} 3 ∧
      (∀ X Y : Matrix (Fin 5) (Fin 5) K, let e := corner (n := 5) (k := 3) (by norm_num)
        (strassen 3 (pad e X) (pad e Y)).value.submatrix e e = X * Y ∧
          (strassen 3 (pad e X) (pad e Y)).products.length = 343) ∧
      5 ^ 3 = 125 ∧ 125 < 343 := by
  refine ⟨⟨by norm_num, fun k hk => ?_⟩, fun X Y => ⟨?_, ?_⟩, by norm_num, by norm_num⟩
  · by_contra small
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : k ≤ 2)
    have hk : 5 ≤ 2 ^ k := hk
    omega
  · ext a b
    rw [Matrix.submatrix_apply, strassen_value, pad_mul]
  · rw [strassen_products]
    norm_num

/-- The operations of a method with seven products and `s` additions, for size `2 ^ k`. -/
def countWith (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * countWith s k + s * 4 ^ k

/-- **Fewer additions.** The count is `(1 + s/3) 7 ^ k - (s/3) 4 ^ k`. The bound that follows is a
constant times `(2 ^ k) ^ (log₂ 7)`. A smaller `s` makes the constant smaller and leaves the
exponent as it is. Strassen's identity is the case `s = 18`. -/
theorem fewer_additions (s k : ℕ) :
    (countWith s k : ℝ) = (1 + s / 3) * 7 ^ k - s / 3 * 4 ^ k ∧
      (countWith s k : ℝ) ≤ (1 + s / 3) * ((2 : ℝ) ^ k) ^ Real.logb 2 7 ∧
      (∀ s' < s, (1 + s' / 3 : ℝ) < 1 + s / 3) ∧ countWith 18 k = strassenCount k := by
  have formula : (countWith s k : ℝ) = (1 + s / 3) * 7 ^ k - s / 3 * 4 ^ k := by
    induction k with
    | zero => simp [countWith]
    | succ k ih =>
      rw [countWith]
      push_cast
      rw [ih]
      ring
  refine ⟨formula, ?_, fun s' less => ?_, ?_⟩
  · rw [formula, ← seven_pow_eq]
    have : (0 : ℝ) ≤ s / 3 * 4 ^ k := by positivity
    linarith
  · have : (s' : ℝ) < s := by exact_mod_cast less
    linarith
  · induction k with
    | zero => rfl
    | succ k ih => rw [countWith, strassenCount, ih (by
        clear ih formula
        induction k with
        | zero => simp [countWith]
        | succ k ih => rw [countWith]; push_cast; rw [ih]; ring)]

/-- **The crossover.** The counts for `k = 9` and `k = 10`, and the differences for smaller
sizes. For `k ≥ 10` we have `7 · 7 ^ k < 2 · 8 ^ k`, so Strassen's method stays ahead. -/
theorem crossover :
    (strassenCount 9 = 280902385 ∧ ordinaryCount (2 ^ 9) = 268173312) ∧
    (strassenCount 10 = 1971035287 ∧ ordinaryCount (2 ^ 10) = 2146435072) ∧
    (∀ k ≥ 10, strassenCount k < ordinaryCount (2 ^ k)) ∧
    (List.range 9).map (fun k => strassenCount k - ordinaryCount (2 ^ k)) =
      [0, 13, 135, 1057, 7335, 46993, 278775, 1488577, 6471495] ∧
    ∀ k < 10, ordinaryCount (2 ^ k) ≤ strassenCount k := by
  refine ⟨by decide +kernel, by decide +kernel, fun k hk => ?_, by decide +kernel,
    ordinary_le_strassen⟩
  have leading : 7 * 7 ^ k < 2 * 8 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ, pow_succ]; omega
  have method := strassenCount_add k
  have ordinary := ordinaryCount_two_pow k
  have : 0 < 4 ^ k := by positivity
  omega

/-! ### Other identities -/

/-- An identity that multiplies `m × m` matrices with `r` products and never exchanges factors:
each product has a combination of entries of the first matrix on the left and one of the second on
the right. It holds for entries in every `K`-algebra, commutative or not. -/
structure BlockIdentity (K : Type) [Field K] (m r : ℕ) where
  left : Fin r → Fin m → Fin m → K
  right : Fin r → Fin m → Fin m → K
  output : Fin r → Fin m → Fin m → K
  holds : ∀ (R : Type) [Ring R] [Algebra K R] (X Y : Matrix (Fin m) (Fin m) R) (i k : Fin m),
    (X * Y) i k = ∑ l, output l i k •
      ((∑ a, ∑ b, left l a b • X a b) * ∑ a, ∑ b, right l a b • Y a b)

/-- Matrices over `K` with rows numbered by `ι` can be multiplied with `r` products of scalars.
Each factor is a linear combination of the entries of one of the matrices. -/
def MultipliesWith (K : Type) [Field K] (ι : Type) [Fintype ι] (r : ℕ) : Prop :=
  ∃ α β γ : Fin r → Matrix ι ι K, ∀ X Y : Matrix ι ι K,
    X * Y = ∑ l, ((∑ i, ∑ j, α l i j * X i j) * ∑ i, ∑ j, β l i j * Y i j) • γ l

/-- Renaming the rows does not change the number of products. -/
theorem MultipliesWith.rename {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ} (e : ι ≃ κ)
    (h : MultipliesWith K ι r) : MultipliesWith K κ r := by
  obtain ⟨α, β, γ, h⟩ := h
  refine ⟨fun l => (α l).submatrix e.symm e.symm, fun l => (β l).submatrix e.symm e.symm,
    fun l => (γ l).submatrix e.symm e.symm, fun X Y => ?_⟩
  have sums : ∀ δ Z : Matrix κ κ K, ∑ i, ∑ j, δ i j * Z i j =
      ∑ i, ∑ j, δ (e i) (e j) * Z (e i) (e j) := by
    intro δ Z
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp _).symm
  have small := h (X.submatrix e e) (Y.submatrix e e)
  rw [Matrix.submatrix_mul_equiv] at small
  ext i k
  have entry := congrFun (congrFun small (e.symm i)) (e.symm k)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at entry
  rw [entry, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, sums ((α l).submatrix e.symm e.symm) X,
    sums ((β l).submatrix e.symm e.symm) Y]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- **One step.** Use the identity for blocks of size `ι`. It asks for `r` products of blocks, and
each takes `s` products of scalars. -/
theorem BlockIdentity.step {m r s : ℕ} (identity : BlockIdentity K m r) {ι : Type} [Fintype ι]
    [DecidableEq ι] (h : MultipliesWith K ι s) : MultipliesWith K (Fin m × ι) (r * s) := by
  obtain ⟨α, β, γ, h⟩ := h
  -- Number the products by a product of blocks and a product inside it.
  let e : Fin (r * s) ≃ Fin r × Fin s := finProdFinEquiv.symm
  refine ⟨fun l => Matrix.of fun p q => identity.left (e l).1 p.1 q.1 * α (e l).2 p.2 q.2,
    fun l => Matrix.of fun p q => identity.right (e l).1 p.1 q.1 * β (e l).2 p.2 q.2,
    fun l => Matrix.of fun p q => identity.output (e l).1 p.1 q.1 * γ (e l).2 p.2 q.2,
    fun X Y => ?_⟩
  let block (Z : Matrix (Fin m × ι) (Fin m × ι) K) : Matrix (Fin m) (Fin m) (Matrix ι ι K) :=
    fun a b => fun i j => Z (a, i) (b, j)
  -- Matrices multiply in blocks.
  have blocks : ∀ a c i k, (X * Y) (a, i) (c, k) = (block X * block Y) a c i k := by
    intro a c i k
    change _ = (∑ b, block X a b * block Y b c) i k
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ =>
      (Matrix.mul_apply (M := block X a b) (N := block Y b c)).symm
  -- A linear form of a combination of blocks is a linear form of the whole matrix.
  have forms : ∀ (δ : Fin m → Fin m → K) (ε : Matrix ι ι K) (Z : Matrix (Fin m × ι) (Fin m × ι) K),
      ∑ i, ∑ j, ε i j * (∑ a, ∑ b, δ a b • block Z a b) i j =
        ∑ p : Fin m × ι, ∑ q : Fin m × ι, δ p.1 q.1 * ε p.2 q.2 * Z p q := by
    intro δ ε Z
    have entry : ∀ i j,
        (∑ a, ∑ b, δ a b • block Z a b) i j = ∑ a, ∑ b, δ a b * Z (a, i) (b, j) := by
      intro i j
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.sum_apply]
      rfl
    simp only [entry, Finset.mul_sum, Fintype.sum_prod_type]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, ε i j * (δ a b * Z (a, i) (b, j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, ε i j * (δ a b * Z (a, i) (b, j)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  ext ⟨a, i⟩ ⟨c, k⟩
  rw [blocks, identity.holds (Matrix ι ι K) (block X) (block Y) a c]
  rw [Matrix.sum_apply, Matrix.sum_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.smul_apply, h, Matrix.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, forms, forms]
  simp only [Equiv.apply_symm_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- **A general identity.** By induction, matrices of size `m ^ k` take `r ^ k` multiplications, and
`r ^ k = (m ^ k) ^ (log_m r)`. -/
theorem general_identity {m r : ℕ} (hm : 2 ≤ m) (identity : BlockIdentity K m r) (k : ℕ) :
    MultipliesWith K (Fin (m ^ k)) (r ^ k) ∧
      ((r ^ k : ℕ) : ℝ) = ((m ^ k : ℕ) : ℝ) ^ Real.logb m r := by
  constructor
  · induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun X Y => ?_⟩
      ext i j
      simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]
    | succ k ih =>
      have next := (identity.step ih).rename finProdFinEquiv
      rwa [← pow_succ', ← pow_succ'] at next
  · -- There is at least one product, because `1 · 1 ≠ 0`.
    have positive : 0 < r := by
      by_contra none
      obtain rfl : r = 0 := by omega
      have entry := identity.holds K 1 1 ⟨0, by omega⟩ ⟨0, by omega⟩
      simp at entry
    have hm0 : (0 : ℝ) < m := by positivity
    have hm1 : (m : ℝ) ≠ 1 := by exact_mod_cast (by omega : m ≠ 1)
    push_cast
    rw [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul hm0.le, mul_comm, Real.rpow_mul hm0.le,
      Real.rpow_logb hm0 hm1 (by exact_mod_cast positive), Real.rpow_natCast]

/-! ### Shared labels and matrix multiplication -/

/-- Applying local maps multiplies the flattening on both sides. -/
theorem flattenA_applyMaps {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C]
    (L : Matrix A' A K) (M : Matrix B' B K) (N : Matrix C' C K) (s : A → B → C → K) :
    flattenA (applyMaps L M N s) =
      L * flattenA s * (Matrix.of fun (p : B' × C') (q : B × C) => M p.1 q.1 * N p.2 q.2).transpose
        := by
  ext i' p
  simp only [flattenA, applyMaps, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  calc _ = ∑ i, ∑ q : B × C, L i' i * M p.1 q.1 * N p.2 q.2 * s i q.1 q.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : B × C, ∑ i, L i' i * M p.1 q.1 * N p.2 q.2 * s i q.1 q.2 := Finset.sum_comm
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- Local maps do not raise the rank of the flattening. -/
theorem rank_flattenA_le {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype B']
    [Fintype C'] {t : A' → B' → C' → K} {s : A → B → C → K} (h : Restricts t s) :
    (flattenA t).rank ≤ (flattenA s).rank := by
  obtain ⟨L, M, N, rfl⟩ := h
  rw [flattenA_applyMaps]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **The rank of the multiplication tensor.** The row of `(i, j)` has a `1` in the column
`((j, i), (i, i))`, and no other row has a nonzero entry there. So the `n²` rows are independent.
Local maps do not raise the rank, so `r ≥ n²` products are needed. -/
theorem multiplication_rank (n : ℕ) :
    (flattenA (matrixTensor K (Fin n))).rank = n ^ 2 ∧
      ∀ r : ℕ, Restricts (matrixTensor K (Fin n)) (sharedLabel (K := K) r) → n ^ 2 ≤ r := by
  have rank : (flattenA (matrixTensor K (Fin n))).rank = n ^ 2 := by
    apply le_antisymm
    · simpa [sq] using (flattenA (matrixTensor K (Fin n))).rank_le_card_height
    · -- Different rows have their nonzero entries in different columns.
      have identity : (flattenA (matrixTensor K (Fin n))).submatrix id
          (fun p : Fin n × Fin n => ((p.2, p.1), (p.1, p.1))) = 1 := by
        ext p q
        simp only [Matrix.submatrix_apply, id, flattenA, matrixTensor, and_true, Matrix.one_apply,
          Prod.ext_iff]
      have bound := Matrix.rank_submatrix_le (flattenA (matrixTensor K (Fin n))) id
        (fun p : Fin n × Fin n => ((p.2, p.1), (p.1, p.1)))
      rwa [identity, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, ← sq] at bound
  refine ⟨rank, fun r h => ?_⟩
  rw [← rank]
  exact (rank_flattenA_le h).trans_eq (rank_flattenA_sharedLabel r)

/-- **Labels from multiplication.** The restrictions of `μ_n` are the contractions of networks with
three wires of dimension `n`. The rate `3/2` is never attained, so `n²` labels are too many. -/
theorem labels_from_multiplication (n : ℕ) :
    (∀ q : ℕ, Realizes K q n n n ↔
      Restricts (sharedLabel (K := K) q) (matrixTensor K (Fin n))) ∧
    (2 ≤ n → ¬ Restricts (sharedLabel (K := K) (n ^ 2)) (matrixTensor K (Fin n))) := by
  have same : ∀ q : ℕ, Realizes K q n n n ↔
      Restricts (sharedLabel (K := K) q) (matrixTensor K (Fin n)) := by
    intro q
    constructor
    · rintro ⟨a, b, c, network⟩
      refine ⟨a.submatrix id Prod.swap, b, c, ?_⟩
      rw [applyMaps_matrixTensor, ← network]
      rfl
    · rintro ⟨L, M, N, equal⟩
      exact ⟨L.submatrix id Prod.swap, M, N, by rw [equal, applyMaps_matrixTensor]⟩
  refine ⟨same, fun hn restricts => ?_⟩
  have two_le : 2 ≤ n ^ 2 := hn.trans (Nat.le_self_pow (by norm_num) n)
  have cheap := leastCost_le ((same _).mpr restricts) (by omega)
  have costs : cost n n n = 3 / 2 * Real.logb 2 ((n ^ 2 : ℕ) : ℝ) := by
    unfold cost
    push_cast
    rw [Real.logb_pow]
    push_cast
    ring
  rw [costs, leastCost_eq_rate_mul K two_le] at cheap
  exact absurd (le_of_mul_le_mul_right cheap (logb_pos_of_two_le two_le))
    (not_le.mpr (rate_gt K two_le))

/-- The shared label with `p` values is a restriction of the one with `q` only for `p ≤ q`. -/
theorem le_of_sharedLabel_restricts {p q : ℕ}
    (h : Restricts (sharedLabel (K := K) p) (sharedLabel (K := K) q)) : p ≤ q := by
  simpa only [rank_flattenA_sharedLabel] using rank_flattenA_le h

/-- Six labels against `r` products: if `μ₂` is a restriction of the shared label with `r`
values, then `3 ^ k ≤ 2 ^ l` implies `6 ^ k ≤ r ^ l`. -/
theorem six_pow_le {r k l : ℕ} (h : Restricts (matrixTensor K (Fin 2)) (sharedLabel (K := K) r))
    (sizes : 3 ^ k ≤ 2 ^ l) : 6 ^ k ≤ r ^ l := by
  -- Copies of the six-label network.
  have labels : Restricts (sharedLabel (K := K) (6 ^ k)) (matrixTensor K (Fin (3 ^ k))) := by
    refine ((labels_from_multiplication (3 ^ k)).1 _).mp ?_
    obtain rfl | one_le : k = 0 ∨ 1 ≤ k := by omega
    · simp only [pow_zero]
      exact path_realizes K 1
    · exact realizes_pow K (six_labels_realizes K) one_le
  -- Send the unused matrix units to zero.
  have smaller : Restricts (matrixTensor K (Fin (3 ^ k))) (matrixTensor K (Fin (2 ^ l))) := by
    let f : Fin (3 ^ k) × Fin (3 ^ k) → Fin (2 ^ l) × Fin (2 ^ l) :=
      Prod.map (Fin.castLE sizes) (Fin.castLE sizes)
    have kept : matrixTensor K (Fin (3 ^ k)) =
        fun p q r => matrixTensor K (Fin (2 ^ l)) (f p) (f q) (f r) := by
      funext p q r
      simp only [f, matrixTensor, Prod.map, Fin.castLE_inj]
    rw [kept]
    exact restricts_select _ f f f
  exact le_of_sharedLabel_restricts ((labels.trans smaller).trans (matrixTensor_restricts_pow h l))

/-- **An inequality between labels.** Strassen's identity gives `6 ^ k ≤ 7 ^ l`. In general, letting
`k` grow gives `log₂ r ≥ log₃ 6`. This is weaker than `r ≥ 4`, since `log₃ 6 < 1.64`. -/
theorem label_inequality :
    (∀ k l : ℕ, 3 ^ k ≤ 2 ^ l → 6 ^ k ≤ 7 ^ l) ∧
    (∀ r : ℕ, Restricts (matrixTensor K (Fin 2)) (sharedLabel (K := K) r) →
      Real.logb 3 6 ≤ Real.logb 2 r ∧ 4 ≤ r ∧ 2 ≤ Real.logb 2 r) ∧
    Real.logb 3 6 < 1.64 := by
  refine ⟨fun k l => six_pow_le (K := K) matrixTensor_two, fun r h => ?_, ?_⟩
  · have four : 4 ≤ r := by simpa using (multiplication_rank 2).2 r h
    have hr : (0 : ℝ) < r := by positivity
    have two : 2 ≤ Real.logb 2 r := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hr]
      norm_num
      exact_mod_cast four
    have log3 : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
    -- The least `l` with `3 ^ k ≤ 2 ^ l` is less than `1 + k log₂ 3`.
    have bound : ∀ k : ℕ, k * Real.logb 2 6 ≤ (1 + k * Real.logb 2 3) * Real.logb 2 r := by
      intro k
      have power : 0 < 3 ^ k := by positivity
      have least : (Nat.clog 2 (3 ^ k) : ℝ) ≤ 1 + k * Real.logb 2 3 := by
        obtain zero | positive : Nat.clog 2 (3 ^ k) = 0 ∨ 1 ≤ Nat.clog 2 (3 ^ k) := by omega
        · rw [zero]
          push_cast
          positivity
        · have large : 2 ≤ 3 ^ k := by
            by_contra small
            rw [Nat.clog_of_right_le_one (by omega)] at positive
            omega
          have logs := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
            (show (2 : ℝ) ^ (Nat.clog 2 (3 ^ k) - 1) ≤ 3 ^ k by
              exact_mod_cast (Nat.pow_pred_clog_lt_self (by norm_num) large).le)
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
            Nat.cast_sub positive] at logs
          push_cast at logs
          linarith
      have labels := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (show (6 : ℝ) ^ k ≤ r ^ Nat.clog 2 (3 ^ k) by
          exact_mod_cast six_pow_le h (Nat.le_pow_clog (by norm_num) (3 ^ k)))
      rw [Real.logb_pow, Real.logb_pow] at labels
      exact labels.trans (mul_le_mul_of_nonneg_right least (by linarith))
    -- Divide by `k` and let `k` grow.
    have limit : Real.logb 2 6 ≤ Real.logb 2 3 * Real.logb 2 r := by
      have right : Tendsto (fun k : ℕ => (1 / (k : ℝ) + Real.logb 2 3) * Real.logb 2 r) atTop
          (𝓝 ((0 + Real.logb 2 3) * Real.logb 2 r)) :=
        (tendsto_one_div_atTop_nhds_zero_nat.add_const _).mul_const _
      rw [zero_add] at right
      refine ge_of_tendsto right ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by positivity
      rw [← mul_le_mul_iff_right₀ hk']
      refine (bound k).trans_eq ?_
      field_simp
    refine ⟨?_, four, two⟩
    have base : Real.logb 3 6 = Real.logb 2 6 / Real.logb 2 3 := by
      simp only [Real.logb]
      field_simp
    rw [base, div_le_iff₀ log3, mul_comm]
    exact limit
  · -- `6 ^ 25 < 3 ^ 41`, and `41/25 = 1.64`.
    have logs := Real.logb_lt_logb (b := 3) (by norm_num) (by norm_num)
      (show (6 : ℝ) ^ 25 < 3 ^ 41 by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at logs
    norm_num at logs ⊢
    linarith

end ATG.Exercises.ManyCopies
