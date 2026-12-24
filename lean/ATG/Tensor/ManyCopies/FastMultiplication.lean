import ATG.Tensor.Cuts
import ATG.Tensor.ManyCopies
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Fast multiplication of large matrices

This file follows the optional last section of chapter 4. It works over an arbitrary field.

1. `strassen` is the method of the text. It divides matrices of size `2 ^ k` into four
   blocks, applies Strassen's identity to the blocks and calls itself for the seven products.
   It returns its result together with a record of the scalar products and the number of
   scalar additions and subtractions, so that the counts are theorems about the method.
2. `Restricts` is the coordinate form of a restriction. `restriction_iff_restricts` compares it
   with the definition of chapter 2.
3. `matrixTensor` is the matrix multiplication tensor in coordinates.

## Sources

The identity is due to Strassen, *Gaussian elimination is not optimal* (1969). No upstream
code is copied. In openai/math (Apache-2.0, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`),
`lean/OAI/LinearAlgebra/MatrixMultiplication/ComplexArithmetic/RecursiveBlockPrograms.lean`
proves a block recursion for programs with registers over the complex numbers. Its count of
additions is an upper bound. The text needs the exact count for one identity.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.ManyCopies

open ATG.Tensor.ExactNetwork

/-! ## Counting operations -/

section Counting

/-- A result, the scalar products used to find it (in order, with both factors), and the number
of scalar additions and subtractions. -/
structure Counted (K α : Type) where
  value : α
  products : List (K × K)
  additions : ℕ

namespace Counted

variable {K α β : Type}

/-- Do one calculation after another. The records are joined. -/
instance : Monad (Counted K) where
  pure a := ⟨a, [], 0⟩
  bind x f := ⟨(f x.value).value, x.products ++ (f x.value).products,
    x.additions + (f x.value).additions⟩

@[simp] theorem value_pure (a : α) : (pure a : Counted K α).value = a := rfl
@[simp] theorem products_pure (a : α) : (pure a : Counted K α).products = [] := rfl
@[simp] theorem additions_pure (a : α) : (pure a : Counted K α).additions = 0 := rfl
@[simp] theorem value_bind (x : Counted K α) (f : α → Counted K β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem products_bind (x : Counted K α) (f : α → Counted K β) :
    (x >>= f).products = x.products ++ (f x.value).products := rfl
@[simp] theorem additions_bind (x : Counted K α) (f : α → Counted K β) :
    (x >>= f).additions = x.additions + (f x.value).additions := rfl

/-- All scalar operations. -/
def operations (x : Counted K α) : ℕ := x.products.length + x.additions

end Counted

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- One multiplication of scalars. -/
def times (x y : K) : Counted K K := ⟨x * y, [(x, y)], 0⟩

/-- Adding two matrices takes one addition for each entry. -/
def plus (X Y : Matrix ι ι K) : Counted K (Matrix ι ι K) :=
  ⟨X + Y, [], Fintype.card ι * Fintype.card ι⟩

/-- Subtracting two matrices takes one subtraction for each entry. -/
def minus (X Y : Matrix ι ι K) : Counted K (Matrix ι ι K) :=
  ⟨X - Y, [], Fintype.card ι * Fintype.card ι⟩

end Counting

/-! ## Strassen's method -/

section Method

/-- Row numbers for a matrix of size `2 ^ k`. The first summand is the upper (or left) half. -/
def Index : ℕ → Type
  | 0 => Unit
  | k + 1 => Index k ⊕ Index k

instance indexFintype : (k : ℕ) → Fintype (Index k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := indexFintype k; inferInstanceAs (Fintype (Index k ⊕ Index k))

instance indexDecidableEq : (k : ℕ) → DecidableEq (Index k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => letI := indexDecidableEq k; inferInstanceAs (DecidableEq (Index k ⊕ Index k))

@[simp] theorem card_index (k : ℕ) : Fintype.card (Index k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Index k ⊕ Index k) = _
    rw [Fintype.card_sum, ih, pow_succ, mul_two]

/-- The usual order of the rows: first the upper half, then the lower half. -/
def indexEquiv : (k : ℕ) → Index k ≃ Fin (2 ^ k)
  | 0 => Equiv.ofUnique Unit (Fin 1)
  | k + 1 => ((indexEquiv k).sumCongr (indexEquiv k)).trans
      (finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two])))

variable {K : Type} [Field K]

/-- Put four blocks together. -/
def joinBlocks {k : ℕ} (A B C D : Matrix (Index k) (Index k) K) :
    Matrix (Index (k + 1)) (Index (k + 1)) K :=
  Matrix.fromBlocks A B C D

/-- **The method of the text.** For `k = 0` it does one multiplication. Otherwise it finds the
seven products of blocks and assembles the answer. In every product the factor from the first
matrix stands on the left. -/
def strassen : (k : ℕ) → Matrix (Index k) (Index k) K → Matrix (Index k) (Index k) K →
    Counted K (Matrix (Index k) (Index k) K)
  | 0, X, Y => do
    let z ← times (X () ()) (Y () ())
    pure fun _ _ => z
  | k + 1, X, Y => do
    let a : Matrix (Index k) (Index k) K := Matrix.toBlocks₁₁ X
    let b : Matrix (Index k) (Index k) K := Matrix.toBlocks₁₂ X
    let c : Matrix (Index k) (Index k) K := Matrix.toBlocks₂₁ X
    let d : Matrix (Index k) (Index k) K := Matrix.toBlocks₂₂ X
    let e : Matrix (Index k) (Index k) K := Matrix.toBlocks₁₁ Y
    let f : Matrix (Index k) (Index k) K := Matrix.toBlocks₁₂ Y
    let g : Matrix (Index k) (Index k) K := Matrix.toBlocks₂₁ Y
    let h : Matrix (Index k) (Index k) K := Matrix.toBlocks₂₂ Y
    let p₁ ← strassen k (← plus a d) (← plus e h)
    let p₂ ← strassen k (← plus c d) e
    let p₃ ← strassen k a (← minus f h)
    let p₄ ← strassen k d (← minus g e)
    let p₅ ← strassen k (← plus a b) h
    let p₆ ← strassen k (← minus c a) (← plus e f)
    let p₇ ← strassen k (← minus b d) (← plus g h)
    let upperLeft ← plus (← minus (← plus p₁ p₄) p₅) p₇
    let upperRight ← plus p₃ p₅
    let lowerLeft ← plus p₂ p₄
    let lowerRight ← plus (← plus (← minus p₁ p₂) p₃) p₆
    pure (joinBlocks upperLeft upperRight lowerLeft lowerRight)

/-- **The identity**, for letters that need not commute. -/
theorem strassen_identity {R : Type*} [Ring R] (a b c d e f g h : R) :
    (a + d) * (e + h) + d * (g - e) - (a + b) * h + (b - d) * (g + h) = a * e + b * g ∧
      a * (f - h) + (a + b) * h = a * f + b * h ∧
      (c + d) * e + d * (g - e) = c * e + d * g ∧
      (a + d) * (e + h) - (c + d) * e + a * (f - h) + (c - a) * (e + f) = c * f + d * h := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

/-- Matrices multiply in blocks by the same rule as `2 × 2` matrices. -/
theorem mul_in_blocks {m : Type} [Fintype m] (X Y : Matrix (m ⊕ m) (m ⊕ m) K) :
    X * Y = Matrix.fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁)
      (X.toBlocks₁₁ * Y.toBlocks₁₂ + X.toBlocks₁₂ * Y.toBlocks₂₂)
      (X.toBlocks₂₁ * Y.toBlocks₁₁ + X.toBlocks₂₂ * Y.toBlocks₂₁)
      (X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂) := by
  rw [← Matrix.fromBlocks_multiply, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]

/-- The method finds the product of the matrices. -/
theorem strassen_value (k : ℕ) (X Y : Matrix (Index k) (Index k) K) :
    (strassen k X Y).value = X * Y := by
  induction k with
  | zero =>
    ext i j
    obtain rfl : i = () := rfl
    obtain rfl : j = () := rfl
    change X () () * Y () () = ∑ t : Unit, X () t * Y t ()
    simp
  | succ k ih =>
    obtain ⟨one, two, three, four⟩ := strassen_identity (Matrix.toBlocks₁₁ X)
      (Matrix.toBlocks₁₂ X) (Matrix.toBlocks₂₁ X) (Matrix.toBlocks₂₂ X) (Matrix.toBlocks₁₁ Y)
      (Matrix.toBlocks₁₂ Y) (Matrix.toBlocks₂₁ Y) (Matrix.toBlocks₂₂ Y)
    have blocks : X * Y = joinBlocks
        (Matrix.toBlocks₁₁ X * Matrix.toBlocks₁₁ Y + Matrix.toBlocks₁₂ X * Matrix.toBlocks₂₁ Y)
        (Matrix.toBlocks₁₁ X * Matrix.toBlocks₁₂ Y + Matrix.toBlocks₁₂ X * Matrix.toBlocks₂₂ Y)
        (Matrix.toBlocks₂₁ X * Matrix.toBlocks₁₁ Y + Matrix.toBlocks₂₂ X * Matrix.toBlocks₂₁ Y)
        (Matrix.toBlocks₂₁ X * Matrix.toBlocks₁₂ Y + Matrix.toBlocks₂₂ X * Matrix.toBlocks₂₂ Y) :=
      mul_in_blocks X Y
    rw [blocks, ← one, ← two, ← three, ← four]
    simp only [strassen, Counted.value_bind, Counted.value_pure, ih, plus, minus]

/-- The method uses `7 ^ k` products of scalars. -/
theorem strassen_products (k : ℕ) (X Y : Matrix (Index k) (Index k) K) :
    (strassen k X Y).products.length = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [strassen, Counted.products_bind, Counted.products_pure, List.length_append, ih,
      plus, minus, List.length_nil]
    ring

/-- The number of additions and subtractions, with a last step for blocks of size `2 ^ k`. -/
theorem strassen_additions_succ (k n : ℕ) (X Y : Matrix (Index (k + 1)) (Index (k + 1)) K)
    (h : ∀ X Y : Matrix (Index k) (Index k) K, (strassen k X Y).additions = n) :
    (strassen (k + 1) X Y).additions = 7 * n + 18 * 4 ^ k := by
  have square : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
  simp only [strassen, Counted.additions_bind, Counted.additions_pure, h, plus, minus,
    card_index, square]
  ring

/-- **Seven to the power `k`.** Matrices of size `2 ^ k` can be multiplied with `7 ^ k`
multiplications of scalars. -/
theorem strassen_powers (k : ℕ) (X Y : Matrix (Index k) (Index k) K) :
    (strassen k X Y).value = X * Y ∧ (strassen k X Y).products.length = 7 ^ k :=
  ⟨strassen_value k X Y, strassen_products k X Y⟩

/-- **Four by four matrices.** There are `49` products instead of `64`. The first seven are those
of the product `(P + S)(P' + S')` of two blocks. The very first multiplies the sums of the
diagonal entries of its factors. -/
theorem four_by_four (X Y : Matrix (Index 2) (Index 2) K) :
    (strassen 2 X Y).products.length = 49 ∧ 4 ^ 3 = 64 ∧
      (strassen 2 X Y).products.take 7 =
        (strassen 1 (Matrix.toBlocks₁₁ X + Matrix.toBlocks₂₂ X)
          (Matrix.toBlocks₁₁ Y + Matrix.toBlocks₂₂ Y)).products ∧
      (strassen 2 X Y).products.head? =
        some
          (Matrix.trace (Matrix.toBlocks₁₁ X + Matrix.toBlocks₂₂ X :
            Matrix (Index 1) (Index 1) K),
          Matrix.trace (Matrix.toBlocks₁₁ Y + Matrix.toBlocks₂₂ Y :
            Matrix (Index 1) (Index 1) K)) := by
  refine ⟨strassen_products 2 X Y, by norm_num, rfl, ?_⟩
  have trace_two : ∀ Z : Matrix (Index 1) (Index 1) K,
      Z.trace = Z (Sum.inl ()) (Sum.inl ()) + Z (Sum.inr ()) (Sum.inr ()) := by
    intro Z
    change ∑ t : Unit ⊕ Unit, Z t t = _
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  rw [trace_two, trace_two]
  rfl

end Method

/-! ## Counting everything -/

section TotalCost

variable {K : Type} [Field K]

/-- The number `F(k)` of scalar operations, given by the recurrence of the text. -/
def strassenCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * strassenCount k + 18 * 4 ^ k

/-- The method uses exactly `F(k)` operations, whatever the entries are. -/
theorem strassen_operations (k : ℕ) (X Y : Matrix (Index k) (Index k) K) :
    (strassen k X Y).operations = strassenCount k := by
  have additions : ∀ k, ∀ X Y : Matrix (Index k) (Index k) K,
      7 ^ k + (strassen k X Y).additions = strassenCount k := by
    intro k
    induction k with
    | zero => intro X Y; rfl
    | succ k ih =>
      intro X Y
      rw [strassen_additions_succ k (strassenCount k - 7 ^ k) X Y fun X Y => by
        have := ih X Y; omega, strassenCount]
      have := ih 0 0
      rw [pow_succ]
      omega
  rw [Counted.operations, strassen_products, additions]

/-- The formula `F(k) = 7 · 7 ^ k - 6 · 4 ^ k`, written without a subtraction. -/
theorem strassenCount_add (k : ℕ) : strassenCount k + 6 * 4 ^ k = 7 * 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [strassenCount, pow_succ, pow_succ]
    omega

/-- Fill a matrix up with zeros. The new row numbers of the old rows are given by `e`. -/
def pad {m n : Type} [Fintype m] [DecidableEq n] (e : m ↪ n) (X : Matrix m m K) : Matrix n n K :=
  fun i j => ∑ a, ∑ b, if e a = i ∧ e b = j then X a b else 0

/-- The old entries are still there. -/
theorem pad_apply {m n : Type} [Fintype m] [DecidableEq m] [DecidableEq n] (e : m ↪ n)
    (X : Matrix m m K) (a b : m) : pad e X (e a) (e b) = X a b := by
  simp only [pad, e.injective.eq_iff, ite_and]
  simp

/-- All other entries are zero. -/
theorem pad_eq_zero {m n : Type} [Fintype m] [DecidableEq n] (e : m ↪ n)
    (X : Matrix m m K) (i j : n) (h : ¬((∃ a, e a = i) ∧ ∃ b, e b = j)) : pad e X i j = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right ?_
  rintro ⟨ha, hb⟩
  exact h ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- The product can be read from the old rows and columns. -/
theorem pad_mul {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ↪ n)
    (X Y : Matrix m m K) (a b : m) : (pad e X * pad e Y) (e a) (e b) = (X * Y) a b := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have outside : ∀ j ∈ Finset.univ, j ∉ Finset.univ.map e →
      pad e X (e a) j * pad e Y j (e b) = 0 := by
    intro j _ hj
    rw [pad_eq_zero e X _ j, zero_mul]
    rintro ⟨_, t, rfl⟩
    exact hj (Finset.mem_map_of_mem e (Finset.mem_univ t))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) outside, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => by rw [pad_apply, pad_apply]

/-- The upper-left corner of a matrix of size `2 ^ k`. -/
def corner {n k : ℕ} (h : n ≤ 2 ^ k) : Fin n ↪ Index k :=
  (Fin.castLEEmb h).trans (indexEquiv k).symm.toEmbedding

/-- `log₂ 7 < 2.81`, because `7 ^ 26 < 2 ^ 73`. -/
theorem logb_seven_lt : Real.logb 2 7 < 2.81 := by
  have := logb_lt_of_pow_lt (x := 7) (n := 73) (m := 26) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- A power of `7` is a power of the size of the matrices. -/
theorem seven_pow_eq (k : ℕ) : (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 7 := by
  rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_natCast]

/-- **Total cost.** The method uses `F(k) = 7 · 7 ^ k - 6 · 4 ^ k` operations. For `n ≥ 1`, fill
the matrices up to the least size `2 ^ k ≥ n` and read the product from the upper-left corner. This
takes fewer than `49 n ^ (log₂ 7)` operations. -/
theorem strassen_cost :
    (∀ (k : ℕ) (X Y : Matrix (Index k) (Index k) K),
      ((strassen k X Y).operations : ℝ) = 7 * 7 ^ k - 6 * 4 ^ k) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ (k : ℕ) (h : n ≤ 2 ^ k), ∀ X Y : Matrix (Fin n) (Fin n) K,
      (strassen k (pad (corner h) X) (pad (corner h) Y)).value.submatrix (corner h) (corner h) =
          X * Y ∧
        ((strassen k (pad (corner h) X) (pad (corner h) Y)).operations : ℝ) <
          49 * (n : ℝ) ^ Real.logb 2 7) ∧
    Real.logb 2 7 < 2.81 := by
  have formula : ∀ (k : ℕ) (X Y : Matrix (Index k) (Index k) K),
      ((strassen k X Y).operations : ℝ) = 7 * 7 ^ k - 6 * 4 ^ k := by
    intro k X Y
    rw [strassen_operations, eq_sub_iff_add_eq]
    exact_mod_cast strassenCount_add k
  refine ⟨formula, fun n hn => ?_, logb_seven_lt⟩
  have enough : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  refine ⟨Nat.clog 2 n, enough, fun X Y => ⟨?_, ?_⟩⟩
  · ext a b
    rw [Matrix.submatrix_apply, strassen_value, pad_mul]
  · rw [formula]
    have exponent : 0 < Real.logb 2 7 := Real.logb_pos (by norm_num) (by norm_num)
    have four : (0 : ℝ) < 4 ^ Nat.clog 2 n := by positivity
    obtain rfl | two_le : n = 1 ∨ 2 ≤ n := by omega
    · norm_num
    · obtain ⟨l, hl⟩ : ∃ l, Nat.clog 2 n = l + 1 :=
        ⟨_, (Nat.sub_add_cancel (Nat.clog_pos (by norm_num) two_le)).symm⟩
      have fewer : 2 ^ l < n := by
        have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) two_le
        rwa [hl] at this
      have smaller : (7 : ℝ) ^ l < (n : ℝ) ^ Real.logb 2 7 := by
        rw [seven_pow_eq]
        exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast fewer) exponent
      rw [hl, pow_succ]
      rw [hl] at four
      linarith

/-- The ordinary method: each of the `n²` entries takes `n` multiplications and `n - 1`
additions. -/
def ordinaryCount (n : ℕ) : ℕ := n ^ 2 * n + n ^ 2 * (n - 1)

/-- For matrices of size `2 ^ k` this is `2 · 8 ^ k - 4 ^ k`. -/
theorem ordinaryCount_two_pow (k : ℕ) : ordinaryCount (2 ^ k) + 4 ^ k = 2 * 8 ^ k := by
  have square : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have cube : 4 ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
  have positive : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have last : 4 ^ k * (2 ^ k - 1) + 4 ^ k = 8 ^ k := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel positive, cube]
  rw [ordinaryCount, square, cube]
  omega

/-- For `k ≤ 9` the ordinary method is at least as good. -/
theorem ordinary_le_strassen : ∀ k < 10, ordinaryCount (2 ^ k) ≤ strassenCount k := by
  decide +kernel

/-- **The crossover.** Among the sizes `2 ^ k`, the first at which Strassen's method uses fewer
operations is `2 ^ 10 = 1024`. -/
theorem strassen_crossover :
    IsLeast {n : ℕ | ∃ k, n = 2 ^ k ∧ strassenCount k < ordinaryCount (2 ^ k)} 1024 := by
  refine ⟨⟨10, by norm_num, by decide +kernel⟩, ?_⟩
  rintro _ ⟨k, rfl, better⟩
  by_contra small
  refine absurd better (not_lt.mpr (ordinary_le_strassen k ?_))
  by_contra large
  exact small ((by norm_num : 1024 = 2 ^ 10).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega)))

end TotalCost

/-! ## Restrictions in coordinates -/

section Restrictions

variable {K : Type} [Field K] {A B C A' B' C' A'' B'' C'' : Type}

section Apply

variable [Fintype A] [Fintype B] [Fintype C]

/-- Apply the matrices `L`, `M` and `N` at the three sites of a tensor. -/
def applyMaps (L : Matrix A' A K) (M : Matrix B' B K) (N : Matrix C' C K) (s : A → B → C → K) :
    A' → B' → C' → K :=
  fun i' j' k' => ∑ i, ∑ j, ∑ k, L i' i * M j' j * N k' k * s i j k

/-- In coordinates, `t` is a restriction of `s` if some matrices at the sites send `s` to
`t`. -/
def Restricts (t : A' → B' → C' → K) (s : A → B → C → K) : Prop :=
  ∃ (L : Matrix A' A K) (M : Matrix B' B K) (N : Matrix C' C K), t = applyMaps L M N s

end Apply

/-- The coordinates of a three-site tensor in given bases. -/
noncomputable def coords {I : Type} [Fintype I] [DecidableEq I] {H : Fin 3 → Type*}
    [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)] (b : ∀ v, Module.Basis I K (H v))
    (T : ⨂[K] v, H v) : I → I → I → K :=
  fun i j k => Cuts.coefficients b T ![i, j, k]

/-- **Choosing bases.** A tensor is a restriction of another in the sense of chapter 2 exactly
when this holds for their coordinates. The bases have the same size at all three sites, which is
true for shared labels and for matrix multiplication. -/
theorem restriction_iff_restricts {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {H H' : Fin 3 → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)]
    [∀ v, AddCommGroup (H' v)] [∀ v, Module K (H' v)] (b : ∀ v, Module.Basis I K (H v))
    (b' : ∀ v, Module.Basis J K (H' v)) (t : ⨂[K] v, H' v) (s : ⨂[K] v, H v) :
    LocalMaps.restriction t s ↔ Restricts (coords b' t) (coords b s) := by
  -- Local maps with matrices `L`, `M` and `N` act on coordinates by `applyMaps`.
  have acts : ∀ D : ∀ v, H v →ₗ[K] H' v, coords b' (PiTensorProduct.map D s) =
      applyMaps (LinearMap.toMatrix (b 0) (b' 0) (D 0)) (LinearMap.toMatrix (b 1) (b' 1) (D 1))
        (LinearMap.toMatrix (b 2) (b' 2) (D 2)) (coords b s) := by
    intro D
    funext i j k
    rw [coords, Cuts.coefficients_map b b' D s, applyMaps,
      ← (Fin.consEquiv fun _ : Fin 3 => I).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin 2 => I).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have same : (Fin.consEquiv fun _ : Fin 3 => I) (x, (Fin.consEquiv fun _ : Fin 2 => I)
        (y, (Equiv.funUnique (Fin 1) I).symm z)) = ![x, y, z] := by
      funext v
      fin_cases v <;> rfl
    rw [same, Fin.prod_univ_three]
    rfl
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨_, _, _, acts D⟩
  · rintro ⟨L, M, N, equal⟩
    let D : ∀ v, H v →ₗ[K] H' v := fun v => Matrix.toLin (b v) (b' v) (![L, M, N] v)
    refine ⟨D, (Basis.piTensorProduct b').repr.injective (Finsupp.ext fun i => ?_)⟩
    have value := (acts D).symm
    simp only [D, LinearMap.toMatrix_toLin] at value
    have entry := congrFun (congrFun (congrFun (equal.trans value) (i 0)) (i 1)) (i 2)
    have same : ![i 0, i 1, i 2] = i := by
      funext v
      fin_cases v <;> rfl
    simpa only [coords, Cuts.coefficients, same] using entry

section Rules

variable [Fintype A] [Fintype B] [Fintype C]

/-- Applying local maps twice is applying their products. -/
theorem Restricts.trans [Fintype A'] [Fintype B'] [Fintype C'] {r : A'' → B'' → C'' → K}
    {t : A' → B' → C' → K} {s : A → B → C → K} (h : Restricts r t) (h' : Restricts t s) :
    Restricts r s := by
  obtain ⟨L', M', N', rfl⟩ := h
  obtain ⟨L, M, N, rfl⟩ := h'
  refine ⟨L' * L, M' * M, N' * N, ?_⟩
  funext i'' j'' k''
  simp only [applyMaps, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  -- Both sides are the same sum over six indices.
  calc _ = ∑ p : (A' × B' × C') × (A × B × C), L' i'' p.1.1 * M' j'' p.1.2.1 * N' k'' p.1.2.2 *
          (L p.1.1 p.2.1 * M p.1.2.1 p.2.2.1 * N p.1.2.2 p.2.2.2 * s p.2.1 p.2.2.1 p.2.2.2) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ p : (A × B × C) × (C' × B' × A'), L' i'' p.2.2.2 * M' j'' p.2.2.1 * N' k'' p.2.1 *
          (L p.2.2.2 p.1.1 * M p.2.2.1 p.1.2.1 * N p.2.1 p.1.2.2 * s p.1.1 p.1.2.1 p.1.2.2) :=
        Fintype.sum_equiv ⟨fun p => (p.2, p.1.2.2, p.1.2.1, p.1.1),
          fun p => ((p.2.2.2, p.2.2.1, p.2.1), p.1), fun _ => rfl, fun _ => rfl⟩ _ _
          fun _ => rfl
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring

/-- Local maps can select and rename coordinates. -/
theorem restricts_select [DecidableEq A] [DecidableEq B] [DecidableEq C] (s : A → B → C → K)
    (f : A' → A) (g : B' → B) (h : C' → C) : Restricts (fun i j k => s (f i) (g j) (h k)) s := by
  refine ⟨fun i' i => if f i' = i then 1 else 0, fun j' j => if g j' = j then 1 else 0,
    fun k' k => if h k' = k then 1 else 0, ?_⟩
  funext i' j' k'
  simp [applyMaps, ite_mul]

/-- **Copies.** The products of the matrices at each site apply both restrictions at once. -/
theorem Restricts.mul {A₁ B₁ C₁ A₁' B₁' C₁' : Type} [Fintype A₁] [Fintype B₁] [Fintype C₁]
    {t : A' → B' → C' → K} {s : A → B → C → K} {t' : A₁' → B₁' → C₁' → K}
    {s' : A₁ → B₁ → C₁ → K} (h : Restricts t s) (h' : Restricts t' s') :
    Restricts (siteProduct t t') (siteProduct s s') := by
  obtain ⟨L, M, N, rfl⟩ := h
  obtain ⟨L', M', N', rfl⟩ := h'
  refine ⟨fun i l => L i.1 l.1 * L' i.2 l.2, fun j l => M j.1 l.1 * M' j.2 l.2,
    fun k l => N k.1 l.1 * N' k.2 l.2, ?_⟩
  funext i j k
  simp only [applyMaps, siteProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end Rules

/-- The images of a shared label are the sums of `q` simple tensors. -/
theorem applyMaps_sharedLabel {q : ℕ} (L : Matrix A' (Fin q) K) (M : Matrix B' (Fin q) K)
    (N : Matrix C' (Fin q) K) (i : A') (j : B') (k : C') :
    applyMaps L M N (sharedLabel q) i j k = ∑ l, L i l * M j l * N k l := by
  simp only [applyMaps, sharedLabel, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x] <;> simp +contextual [eq_comm]

end Restrictions

/-! ## The matrix multiplication tensor -/

section MatrixTensor

variable (K : Type) [Field K] (ι : Type) [DecidableEq ι]

/-- The tensor `Σ E^{ij} ⊗ E^{jk} ⊗ E_{ik}` in coordinates. The first site holds the pair
`(i, j)`, the second `(j, k)` and the third `(i, k)`. -/
def matrixTensor : ι × ι → ι × ι → ι × ι → K :=
  fun p q r => if p.1 = r.1 ∧ p.2 = q.1 ∧ q.2 = r.2 then 1 else 0

variable {K ι}

/-- Evaluating the first two factors on `X` and `Y` gives the entries of `XY`. -/
theorem matrixTensor_describes [Fintype ι] (X Y : Matrix ι ι K) (i k : ι) :
    ∑ p, ∑ q, matrixTensor K ι p q (i, k) * X p.1 p.2 * Y q.1 q.2 = (X * Y) i k := by
  simp only [matrixTensor, Fintype.sum_prod_type, Matrix.mul_apply, ite_and, ite_mul, one_mul,
    zero_mul]
  simp

/-- **A triangle of wires.** The network with identity matrices at its sites contracts to the
matrix multiplication tensor. Its wires `AB`, `AC` and `BC` carry `j`, `i` and `k`, so the
wire values at the first site are read in the order `(j, i)`. -/
theorem multiplication_is_triangle [Fintype ι] :
    contract ((1 : Matrix (ι × ι) (ι × ι) K).submatrix id Prod.swap)
      (1 : Matrix (ι × ι) (ι × ι) K) (1 : Matrix (ι × ι) (ι × ι) K) = matrixTensor K ι := by
  funext p q r
  obtain ⟨i, j⟩ := p
  obtain ⟨j', k⟩ := q
  obtain ⟨i', k'⟩ := r
  simp only [contract, matrixTensor, Matrix.submatrix_apply, Matrix.one_apply, id, Prod.swap,
    Prod.ext_iff, ite_and, mul_ite, mul_one, mul_zero]
  simp
  split_ifs <;> simp_all

/-- Applying matrices to the tensor puts them at the sites of the triangle. -/
theorem applyMaps_matrixTensor [Fintype ι] {A B C : Type} (L : Matrix A (ι × ι) K)
    (M : Matrix B (ι × ι) K) (N : Matrix C (ι × ι) K) :
    applyMaps L M N (matrixTensor K ι) = contract (L.submatrix id Prod.swap) M N := by
  funext a b c
  simp only [applyMaps, contract, matrixTensor, Fintype.sum_prod_type, Matrix.submatrix_apply, id,
    Prod.swap, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- A pair of rows of small matrices is a row of a large one. This renames both indices. -/
def mergePairs {ι' κ : Type} (e : ι × ι' ≃ κ) (p : (ι × ι) × (ι' × ι')) : κ × κ :=
  (e (p.1.1, p.2.1), e (p.1.2, p.2.2))

omit [DecidableEq ι] in
theorem mergePairs_bijective {ι' κ : Type} (e : ι × ι' ≃ κ) :
    Function.Bijective (mergePairs e) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p => (((e.symm p.1).1, (e.symm p.2).1), ((e.symm p.1).2, (e.symm p.2).2)), ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; simp [mergePairs]
  · rintro ⟨a, b⟩; simp [mergePairs]

/-- **Sizes multiply.** After renaming pairs of indices, `μ_m ⊠ μ_n` is `μ_{mn}`. -/
theorem matrixTensor_product {ι' κ : Type} [DecidableEq ι'] [DecidableEq κ] (e : ι × ι' ≃ κ)
    (p q r : (ι × ι) × (ι' × ι')) :
    siteProduct (matrixTensor K ι) (matrixTensor K ι') p q r =
      matrixTensor K κ (mergePairs e p) (mergePairs e q) (mergePairs e r) := by
  simp only [siteProduct, matrixTensor, mergePairs, e.injective.eq_iff, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Restrictions of matrix multiplication to shared labels multiply. -/
theorem matrixTensor_restricts_mul {ι' κ : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [DecidableEq κ] (e : ι × ι' ≃ κ) {r s : ℕ}
    (h : Restricts (matrixTensor K ι) (sharedLabel (K := K) r))
    (h' : Restricts (matrixTensor K ι') (sharedLabel (K := K) s)) :
    Restricts (matrixTensor K κ) (sharedLabel (K := K) (r * s)) := by
  -- Rename the rows and columns on the left, and the labels on the right.
  have left : Restricts (matrixTensor K κ)
      (siteProduct (matrixTensor K ι) (matrixTensor K ι')) := by
    let back := (Equiv.ofBijective _ (mergePairs_bijective e)).symm
    have renamed := restricts_select (siteProduct (matrixTensor K ι) (matrixTensor K ι'))
      back back back
    have undo : ∀ p, mergePairs e (back p) = p :=
      Equiv.ofBijective_apply_symm_apply _ (mergePairs_bijective e)
    simpa only [matrixTensor_product e, undo] using renamed
  have right : Restricts (siteProduct (sharedLabel (K := K) r) (sharedLabel s))
      (sharedLabel (K := K) (r * s)) := by
    have renamed := restricts_select (sharedLabel (K := K) (r * s)) (finProdFinEquiv (m := r))
      finProdFinEquiv finProdFinEquiv
    convert renamed using 4 with i j k
    exact sharedLabel_product r s i j k
  exact left.trans ((h.mul h').trans right)

/-- For `k = 0` there is one product. -/
theorem matrixTensor_one : Restricts (matrixTensor K (Fin 1)) (sharedLabel (K := K) 1) := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  funext p q r
  refine Eq.trans ?_ (applyMaps_sharedLabel _ _ _ p q r).symm
  simp [matrixTensor, Subsingleton.elim (α := Fin 1) _ 0]

/-- Powers of one restriction. -/
theorem matrixTensor_restricts_pow {m r : ℕ}
    (h : Restricts (matrixTensor K (Fin m)) (sharedLabel (K := K) r)) (k : ℕ) :
    Restricts (matrixTensor K (Fin (m ^ k))) (sharedLabel (K := K) (r ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact matrixTensor_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact matrixTensor_restricts_mul finProdFinEquiv ih h

/-- The left factors `a + d`, `c + d`, `a`, `d`, `a + b`, `c - a`, `b - d`. -/
def strassenLeft : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ := fun p =>
  !![![1, 0, 1, 0, 1, -1, 0], ![0, 0, 0, 0, 1, 0, 1];
    ![0, 1, 0, 0, 0, 1, 0], ![1, 1, 0, 1, 0, 0, -1]] p.1 p.2

/-- The right factors `e + h`, `e`, `f - h`, `g - e`, `h`, `e + f`, `g + h`. -/
def strassenRight : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ := fun p =>
  !![![1, 1, 0, -1, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 0];
    ![0, 0, 0, 1, 0, 0, 1], ![1, 0, -1, 0, 1, 0, 1]] p.1 p.2

/-- The signs with which the seven products enter the four entries of the answer. -/
def strassenOutput : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ := fun p =>
  !![![1, 0, 0, 1, -1, 0, 1], ![0, 0, 1, 0, 1, 0, 0];
    ![0, 1, 0, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 1, 0]] p.1 p.2

/-- Strassen's identity says that `μ₂` is a restriction of the shared label with seven
values. The identity has whole coefficients, so it holds over every field. -/
theorem matrixTensor_two : Restricts (matrixTensor K (Fin 2)) (sharedLabel (K := K) 7) := by
  have whole : ∀ p q r : Fin 2 × Fin 2, ∑ l, strassenLeft p l * strassenRight q l *
      strassenOutput r l = if p.1 = r.1 ∧ p.2 = q.1 ∧ q.2 = r.2 then 1 else 0 := by
    decide +kernel
  refine ⟨fun p l => strassenLeft p l, fun q l => strassenRight q l,
    fun r l => strassenOutput r l, ?_⟩
  funext p q r
  refine Eq.trans ?_ (applyMaps_sharedLabel _ _ _ p q r).symm
  have := congrArg (Int.cast : ℤ → K) (whole p q r)
  push_cast at this
  exact this.symm

/-- **Copies of restrictions.** Copies of restrictions are restrictions of copies, the sizes of
matrix multiplication tensors multiply, and `μ_{2 ^ k}` is a restriction of the shared label with
`7 ^ k` values. -/
theorem restriction_product :
    (∀ {A B C A' B' C' A₁ B₁ C₁ A₁' B₁' C₁' : Type} [Fintype A] [Fintype B] [Fintype C]
      [Fintype A₁] [Fintype B₁] [Fintype C₁] (t : A' → B' → C' → K) (s : A → B → C → K)
      (t' : A₁' → B₁' → C₁' → K) (s' : A₁ → B₁ → C₁ → K), Restricts t s → Restricts t' s' →
        Restricts (siteProduct t t') (siteProduct s s')) ∧
    (∀ (m n : ℕ) (p q r : (Fin m × Fin m) × (Fin n × Fin n)),
      siteProduct (matrixTensor K (Fin m)) (matrixTensor K (Fin n)) p q r =
        matrixTensor K (Fin (m * n)) (mergePairs finProdFinEquiv p) (mergePairs finProdFinEquiv q)
          (mergePairs finProdFinEquiv r)) ∧
    ∀ k : ℕ, Restricts (matrixTensor K (Fin (2 ^ k))) (sharedLabel (K := K) (7 ^ k)) :=
  ⟨fun _ _ _ _ h h' => h.mul h', fun _ _ => matrixTensor_product finProdFinEquiv,
    matrixTensor_restricts_pow matrixTensor_two⟩

end MatrixTensor

end ATG.Tensor.ManyCopies
