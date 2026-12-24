import ATG.Tensor.Cuts
import ATG.Tensor.RankStability
import Mathlib.Data.ZMod.Basic

/-!
# Rank with a small error and a divisible error

This file follows chapter 11 of the book, "Two kinds of error". The tensors are real
functions of the outputs of the sites, and flattenings and ranks come from
`ATG.Tensor.Cuts`.

1. `labelProduct` is a product of shared labels. Across every cut its flattening consists of
   copies of one identity matrix (`flattening_identity_blocks`).
2. An error whose entries are divisible by `2 ^ q` does not lower the rank
   (`rank_ge_of_divisible`), because a block keeps an odd determinant.
3. An error of relative size `ε` lowers it at most by the fraction `ε²` (`rank_ge_of_small`).
   This uses `ATG.Tensor.RankStability` on the block with the smallest error
   (`exists_good_block`).
4. `two_errors_example` and `rank_one_family` show that the two errors together can do more.

The main theorem is Theorem 2.1 of *Arithmetic Tensor Geometry* (OpenAI, December 2026),
Section 2. No upstream proof of it was found in openai/math at revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, and no upstream code is copied.
-/

open scoped BigOperators

namespace ATG.Tensor.TwoErrors

open ATG.Tensor.Cuts ATG.Tensor.RankStability

/-! ## Products of shared labels -/

/-- The data of a product of shared labels on the sites `V`: each label `ν` belongs to a nonempty
set of sites and has `values ν ≥ 1` values. -/
structure Labels (V L : Type) where
  sites : L → Finset V
  nonempty : ∀ ν, (sites ν).Nonempty
  values : L → ℕ
  values_pos : ∀ ν, 1 ≤ values ν

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- An output at the site `v` is a value of every label that `v` belongs to. -/
abbrev Labels.Output (P : Labels V L) (v : V) : Type :=
  ∀ ν : {ν // v ∈ P.sites ν}, Fin (P.values ν.1)

open Classical in
/-- **Product of shared labels.** The coefficient is `1` if, for every label, all its sites
choose the same value, and `0` otherwise. -/
noncomputable def labelProduct (P : Labels V L) : (∀ v, P.Output v) → ℝ :=
  fun i => if ∀ (ν : L) (v w : V) (hv : v ∈ P.sites ν) (hw : w ∈ P.sites ν),
    i v ⟨ν, hv⟩ = i w ⟨ν, hw⟩ then 1 else 0

/-! ## Identity blocks -/

section Blocks

variable (P : Labels V L) (S : Finset V)

/-- Values of the labels whose sites all lie in `S`. -/
abbrev Inner := ∀ ν : {ν // P.sites ν ⊆ S}, Fin (P.values ν.1)

/-- Values of the labels whose sites all lie outside `S`. -/
abbrev Outer := ∀ ν : {ν // ∀ v ∈ P.sites ν, v ∉ S}, Fin (P.values ν.1)

/-- Values of the labels that cross the cut. -/
abbrev Cross := ∀ ν : {ν // ¬ P.sites ν ⊆ S ∧ ¬ ∀ v ∈ P.sites ν, v ∉ S}, Fin (P.values ν.1)

variable {P S}

/-- The row `(g, x)`: the sites in `S` read the inner labels from `g` and the crossing labels
from `x`. -/
def row (g : Inner P S) (x : Cross P S) : ∀ v : {v // v ∈ S}, P.Output v :=
  fun v ν => if h : P.sites ν.1 ⊆ S then g ⟨ν.1, h⟩
    else x ⟨ν.1, h, fun out => out v.1 ν.2 v.2⟩

/-- The column `(h, y)`: the sites outside `S` read the outer labels from `h` and the crossing
labels from `y`. -/
def col (h : Outer P S) (y : Cross P S) : ∀ v : {v // v ∉ S}, P.Output v :=
  fun v ν => if o : ∀ w ∈ P.sites ν.1, w ∉ S then h ⟨ν.1, o⟩
    else y ⟨ν.1, fun inside => v.2 (inside ν.2), o⟩

/-- One value for every label, read from `g`, `h` or `x`. -/
def common (g : Inner P S) (h : Outer P S) (x : Cross P S) (ν : L) : Fin (P.values ν) :=
  if i : P.sites ν ⊆ S then g ⟨ν, i⟩ else if o : ∀ w ∈ P.sites ν, w ∉ S then h ⟨ν, o⟩
    else x ⟨ν, i, o⟩

omit [Fintype L] [DecidableEq L] in
/-- In the pattern of the row `(g, x)` and the column `(h, x)`, every site reads the common
value of each of its labels. -/
theorem join_row_col (g : Inner P S) (h : Outer P S) (x : Cross P S) (v : V) (ν : L)
    (hv : v ∈ P.sites ν) : joinLabels S (row g x) (col h x) v ⟨ν, hv⟩ = common g h x ν := by
  by_cases hS : v ∈ S
  · rw [congrFun (joinLabels_mem S (row g x) (col h x) ⟨v, hS⟩) ⟨ν, hv⟩]
    unfold row common
    split_ifs <;> first
      | rfl
      | exact absurd (‹P.sites ν ⊆ S› hv) hS
      | exact absurd hS (‹∀ w ∈ P.sites ν, w ∉ S› v hv)
  · rw [congrFun (joinLabels_notMem S (row g x) (col h x) ⟨v, hS⟩) ⟨ν, hv⟩]
    unfold col common
    split_ifs <;> first
      | rfl
      | exact absurd (‹P.sites ν ⊆ S› hv) hS

omit [Fintype V] [Fintype L] [DecidableEq L] in
/-- A site in `S` reads the inner and crossing labels from the row. -/
theorem join_mem (a : ∀ v : {v // v ∈ S}, P.Output v) (b : ∀ v : {v // v ∉ S}, P.Output v)
    {v : V} (hS : v ∈ S) {ν : L} (hv : v ∈ P.sites ν) :
    joinLabels S a b v ⟨ν, hv⟩ = a ⟨v, hS⟩ ⟨ν, hv⟩ :=
  congrFun (joinLabels_mem S a b ⟨v, hS⟩) ⟨ν, hv⟩

omit [Fintype V] [Fintype L] [DecidableEq L] in
/-- A site outside `S` reads the outer and crossing labels from the column. -/
theorem join_notMem (a : ∀ v : {v // v ∈ S}, P.Output v) (b : ∀ v : {v // v ∉ S}, P.Output v)
    {v : V} (hS : v ∉ S) {ν : L} (hv : v ∈ P.sites ν) :
    joinLabels S a b v ⟨ν, hv⟩ = b ⟨v, hS⟩ ⟨ν, hv⟩ :=
  congrFun (joinLabels_notMem S a b ⟨v, hS⟩) ⟨ν, hv⟩

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- A crossing label has a site in `S` and a site outside `S`. -/
theorem crossing_sites {ν : L} (i : ¬ P.sites ν ⊆ S) (o : ¬ ∀ v ∈ P.sites ν, v ∉ S) :
    (∃ v ∈ P.sites ν, v ∈ S) ∧ ∃ w ∈ P.sites ν, w ∉ S := by
  refine ⟨?_, Finset.not_subset.mp i⟩
  push Not at o
  exact o

omit [DecidableEq L] in
/-- **The entries of a block.** The row `(g, x)` and the column `(h, y)` meet in a `1` exactly
when `x = y`. -/
theorem flattening_row_col (g : Inner P S) (h : Outer P S) (x y : Cross P S) :
    flattening S (labelProduct P) (row g x) (col h y) = if x = y then 1 else 0 := by
  unfold flattening labelProduct
  by_cases same : x = y
  · subst same
    rw [ite_eq_left rfl, ite_eq_left]
    intro ν v w hv hw
    rw [join_row_col, join_row_col]
  · rw [ite_eq_right same, ite_eq_right]
    intro agree
    refine same (funext fun ν => ?_)
    obtain ⟨⟨v, hv, hS⟩, ⟨w, hw, hT⟩⟩ := crossing_sites ν.2.1 ν.2.2
    have := agree ν.1 v w hv hw
    rw [join_mem _ _ hS, join_notMem _ _ hT] at this
    unfold row col at this
    rw [dite_eq_right ν.2.1, dite_eq_right ν.2.2] at this
    exact this

/-- A site of each label, chosen once. -/
noncomputable def site (P : Labels V L) (ν : L) : V := (P.nonempty ν).choose

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
theorem site_mem (P : Labels V L) (ν : L) : site P ν ∈ P.sites ν := (P.nonempty ν).choose_spec

omit [DecidableEq L] in
/-- **No other nonzero entries.** A nonzero entry lies in a row `(g, x)` and a column `(h, x)`. -/
theorem exists_row_col {a : ∀ v : {v // v ∈ S}, P.Output v} {b : ∀ v : {v // v ∉ S}, P.Output v}
    (nonzero : flattening S (labelProduct P) a b ≠ 0) :
    ∃ g h x, a = row g x ∧ b = col h x := by
  unfold flattening labelProduct at nonzero
  rw [ne_eq, ite_eq_right_iff, not_imp] at nonzero
  obtain ⟨agree, -⟩ := nonzero
  -- Every site reads the value that the chosen site of the label reads.
  let c : ∀ ν, Fin (P.values ν) := fun ν => joinLabels S a b (site P ν) ⟨ν, site_mem P ν⟩
  have value : ∀ (v : V) (ν : L) (hv : v ∈ P.sites ν), joinLabels S a b v ⟨ν, hv⟩ = c ν :=
    fun v ν hv => agree ν v (site P ν) hv (site_mem P ν)
  refine ⟨fun ν => c ν, fun ν => c ν, fun ν => c ν, funext fun v => funext fun ν => ?_,
    funext fun v => funext fun ν => ?_⟩
  · rw [← join_mem a b v.2 ν.2, value]
    unfold row
    split_ifs <;> rfl
  · rw [← join_notMem a b v.2 ν.2, value]
    unfold col
    split_ifs <;> rfl

omit [Fintype V] [Fintype L] [DecidableEq L] in
/-- Different pairs give different rows. -/
theorem row_injective : Function.Injective fun p : Inner P S × Cross P S => row p.1 p.2 := by
  rintro ⟨g, x⟩ ⟨g', x'⟩ equal
  have read : ∀ (v : V) (hS : v ∈ S) (ν : L) (hv : v ∈ P.sites ν),
      row g x ⟨v, hS⟩ ⟨ν, hv⟩ = row g' x' ⟨v, hS⟩ ⟨ν, hv⟩ :=
    fun v hS ν hv => congrFun (congrFun equal ⟨v, hS⟩) ⟨ν, hv⟩
  refine Prod.ext (funext fun ν => ?_) (funext fun ν => ?_)
  · have := read (site P ν) (ν.2 (site_mem P ν)) ν (site_mem P ν)
    unfold row at this
    rwa [dite_eq_left ν.2, dite_eq_left ν.2] at this
  · obtain ⟨⟨v, hv, hS⟩, -⟩ := crossing_sites ν.2.1 ν.2.2
    have := read v hS ν hv
    unfold row at this
    rwa [dite_eq_right ν.2.1, dite_eq_right ν.2.1] at this

omit [Fintype L] [DecidableEq L] in
/-- Different pairs give different columns. -/
theorem col_injective : Function.Injective fun p : Outer P S × Cross P S => col p.1 p.2 := by
  rintro ⟨h, y⟩ ⟨h', y'⟩ equal
  have read : ∀ (v : V) (hS : v ∉ S) (ν : L) (hv : v ∈ P.sites ν),
      col h y ⟨v, hS⟩ ⟨ν, hv⟩ = col h' y' ⟨v, hS⟩ ⟨ν, hv⟩ :=
    fun v hS ν hv => congrFun (congrFun equal ⟨v, hS⟩) ⟨ν, hv⟩
  refine Prod.ext (funext fun ν => ?_) (funext fun ν => ?_)
  · have := read (site P ν) (ν.2 _ (site_mem P ν)) ν (site_mem P ν)
    unfold col at this
    rwa [dite_eq_left ν.2, dite_eq_left ν.2] at this
  · obtain ⟨-, ⟨w, hw, hT⟩⟩ := crossing_sites ν.2.1 ν.2.2
    have := read w hT ν hw
    unfold col at this
    rwa [dite_eq_right ν.2.2, dite_eq_right ν.2.2] at this

/-- The rows that read `x` on the crossing labels. -/
noncomputable def rowPart (a : ∀ v : {v // v ∈ S}, P.Output v) (x : Cross P S) : ℝ :=
  open Classical in if ∃ g, a = row g x then 1 else 0

/-- The columns that read `x` on the crossing labels. -/
noncomputable def colPart (b : ∀ v : {v // v ∉ S}, P.Output v) (x : Cross P S) : ℝ :=
  open Classical in if ∃ h, b = col h x then 1 else 0

theorem rowPart_row (g : Inner P S) (x z : Cross P S) :
    rowPart (row g x) z = if x = z then 1 else 0 := by
  unfold rowPart
  congr 1
  refine propext ⟨fun ⟨g', e⟩ => (Prod.ext_iff.mp (row_injective (P := P) (S := S)
    (a₁ := (g, x)) (a₂ := (g', z)) e)).2, fun e => ⟨g, e ▸ rfl⟩⟩

theorem colPart_col (h : Outer P S) (y z : Cross P S) :
    colPart (col h y) z = if y = z then 1 else 0 := by
  unfold colPart
  congr 1
  refine propext ⟨fun ⟨h', e⟩ => (Prod.ext_iff.mp (col_injective (P := P) (S := S)
    (a₁ := (h, y)) (a₂ := (h', z)) e)).2, fun e => ⟨h, e ▸ rfl⟩⟩

/-- The flattening factors through the values of the crossing labels. -/
theorem flattening_eq_mul : flattening S (labelProduct P) =
    Matrix.of (fun a x => rowPart a x) * (Matrix.of fun b x => colPart b x).transpose := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply]
  by_cases ha : ∃ g x, a = row g x
  · by_cases hb : ∃ h y, b = col h y
    · obtain ⟨g, x, rfl⟩ := ha
      obtain ⟨h, y, rfl⟩ := hb
      simp only [rowPart_row, colPart_col, flattening_row_col, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      by_cases e : x = y
      · simp [e]
      · simp [e, Ne.symm e]
    · have zero : flattening S (labelProduct P) a b = 0 := by
        by_contra nonzero
        obtain ⟨g, h, x, -, rfl⟩ := exists_row_col nonzero
        exact hb ⟨h, x, rfl⟩
      rw [zero]
      refine (Finset.sum_eq_zero fun z _ => ?_).symm
      have : colPart b z = 0 := by
        unfold colPart
        rw [ite_eq_right]
        rintro ⟨h, rfl⟩
        exact hb ⟨h, z, rfl⟩
      rw [this, mul_zero]
  · have zero : flattening S (labelProduct P) a b = 0 := by
      by_contra nonzero
      obtain ⟨g, h, x, rfl, -⟩ := exists_row_col nonzero
      exact ha ⟨g, x, rfl⟩
    rw [zero]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    have : rowPart a z = 0 := by
      unfold rowPart
      rw [ite_eq_right]
      rintro ⟨g, rfl⟩
      exact ha ⟨g, z, rfl⟩
    rw [this, zero_mul]

/-- The first value of every inner label. -/
def firstInner : Inner P S := fun ν => ⟨0, P.values_pos ν.1⟩

/-- The first value of every outer label. -/
def firstOuter : Outer P S := fun ν => ⟨0, P.values_pos ν.1⟩

/-- The block of a tensor `T` at the pair `(g, h)`: the rows `(g, x)` and the columns `(h, y)`. -/
def block (T : (∀ v, P.Output v) → ℝ) (g : Inner P S) (h : Outer P S) :
    Matrix (Cross P S) (Cross P S) ℝ :=
  (flattening S T).submatrix (fun x => row g x) (fun y => col h y)

/-- Every block of the product of shared labels is an identity matrix. -/
theorem block_labelProduct (g : Inner P S) (h : Outer P S) : block (labelProduct P) g h = 1 := by
  ext x y
  rw [block, Matrix.submatrix_apply, flattening_row_col, Matrix.one_apply]

/-- The rank of a block of a tensor is at most its rank across the cut. -/
theorem rank_block_le (T : (∀ v, P.Output v) → ℝ) (g : Inner P S) (h : Outer P S) :
    (block T g h).rank ≤ cutRank S T :=
  Matrix.rank_submatrix_le _ _ _

/-- The rank across the cut is the number of values of the crossing labels. -/
theorem cutRank_labelProduct : cutRank S (labelProduct P) = Fintype.card (Cross P S) := by
  apply le_antisymm
  · rw [cutRank, flattening_eq_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · have bound := rank_block_le (labelProduct P) (firstInner (P := P) (S := S)) firstOuter
    rwa [block_labelProduct, Matrix.rank_one] at bound

/-! ## The Frobenius norm -/

/-- **Frobenius norm** of a real matrix. -/
noncomputable def frobeniusNorm {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  √(∑ i, ∑ j, M i j ^ 2)

/-- The Frobenius norm of a tensor, from all its coefficients. -/
noncomputable def tensorNorm {ι : Type} [Fintype ι] (T : ι → ℝ) : ℝ := √(∑ i, T i ^ 2)

theorem frobeniusNorm_sq {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem tensorNorm_sq {ι : Type} [Fintype ι] (T : ι → ℝ) : tensorNorm T ^ 2 = ∑ i, T i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For real square matrices, `frobeniusSq` of `ATG.Tensor.RankStability` is the square of the
Frobenius norm. -/
theorem frobeniusSq_eq {n : Type} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusSq M = frobeniusNorm M ^ 2 := by
  simp [frobeniusSq, frobeniusNorm_sq, Real.norm_eq_abs, sq_abs]

/-- A flattening only rearranges the coefficients, so it has the same norm. -/
theorem frobeniusNorm_flattening {O : V → Type} [∀ v, Fintype (O v)] (S : Finset V)
    (T : (∀ v, O v) → ℝ) : frobeniusNorm (flattening S T) = tensorNorm T := by
  unfold frobeniusNorm tensorNorm
  congr 1
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ S) O).symm, Fintype.sum_prod_type]
  rfl

/-- A product of shared labels has `‖Y‖² = N r`, where `N` is the number of blocks. -/
theorem tensorNorm_labelProduct_sq :
    tensorNorm (labelProduct P) ^ 2 =
      Fintype.card (Inner P S) * Fintype.card (Outer P S) * Fintype.card (Cross P S) := by
  rw [← frobeniusNorm_flattening S, frobeniusNorm_sq]
  -- The entries are `0` and `1`, so their squares are the entries.
  have square : ∀ a b, flattening S (labelProduct P) a b ^ 2 = flattening S (labelProduct P) a b := by
    intro a b
    unfold flattening labelProduct
    split_ifs <;> norm_num
  have rows : ∀ x : Cross P S, ∑ a, rowPart (P := P) a x = Fintype.card (Inner P S) := by
    intro x
    unfold rowPart
    rw [Finset.sum_boole]
    congr 1
    rw [show (Finset.univ.filter fun a => ∃ g, a = row g x) =
      Finset.univ.image fun g => row g x by ext; simp [eq_comm]]
    exact Finset.card_image_of_injective _ fun g g' e => (Prod.ext_iff.mp
      (row_injective (P := P) (S := S) (a₁ := (g, x)) (a₂ := (g', x)) e)).1
  have cols : ∀ x : Cross P S, ∑ b, colPart (P := P) b x = Fintype.card (Outer P S) := by
    intro x
    unfold colPart
    rw [Finset.sum_boole]
    congr 1
    rw [show (Finset.univ.filter fun b => ∃ h, b = col h x) =
      Finset.univ.image fun h => col h x by ext; simp [eq_comm]]
    exact Finset.card_image_of_injective _ fun h h' e => (Prod.ext_iff.mp
      (col_injective (P := P) (S := S) (a₁ := (h, x)) (a₂ := (h', x)) e)).1
  simp only [square]
  rw [flattening_eq_mul]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.sum_mul_sum, rows, cols, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Identity blocks.** Across every cut, the nonzero rows of the flattening of a product of
shared labels are the rows `(g, x)` and its nonzero columns are the columns `(h, y)`, each given
once. The entry in row `(g, x)` and column `(h, y)` is `1` if `x = y` and `0` otherwise. There are
`r` values `x` and `N` pairs `(g, h)`, the rank is `r` and `‖Y‖² = N r`. -/
theorem flattening_identity_blocks :
    (∀ g h x y, flattening S (labelProduct P) (row g x) (col h y) = if x = y then 1 else 0) ∧
    (∀ a b, flattening S (labelProduct P) a b ≠ 0 → ∃ g h x, a = row g x ∧ b = col h x) ∧
    Function.Injective (fun p : Inner P S × Cross P S => row p.1 p.2) ∧
    Function.Injective (fun p : Outer P S × Cross P S => col p.1 p.2) ∧
    Fintype.card (Cross P S) = ∏ ν : {ν // ¬ P.sites ν ⊆ S ∧ ¬ ∀ v ∈ P.sites ν, v ∉ S},
      P.values ν.1 ∧
    cutRank S (labelProduct P) = Fintype.card (Cross P S) ∧
    tensorNorm (labelProduct P) ^ 2 =
      Fintype.card (Inner P S) * Fintype.card (Outer P S) * Fintype.card (Cross P S) :=
  ⟨fun g h x y => flattening_row_col g h x y, fun _ _ => exists_row_col, row_injective,
    col_injective, by simp, cutRank_labelProduct, tensorNorm_labelProduct_sq⟩

end Blocks

/-! ## A divisible error -/

section Divisible

variable {P : Labels V L} {S : Finset V}

/-- If `q ≥ 1`, an identity matrix minus multiples of `2 ^ q` has an odd determinant. -/
theorem det_ne_zero_of_even {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} (hq : 1 ≤ q)
    (G : Matrix n n ℝ) (hG : ∀ i j, ∃ k : ℤ, G i j = 2 ^ q * k) : (1 - G).det ≠ 0 := by
  choose N hN using hG
  have whole : 1 - G = ((1 : Matrix n n ℤ) - (2 ^ q : ℤ) • Matrix.of N).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [Matrix.one_apply, hN]
  -- Modulo `2` the matrix is the identity.
  set M := (1 : Matrix n n ℤ) - (2 ^ q : ℤ) • Matrix.of N with hM
  have odd : ((M.det : ℤ) : ZMod 2) = 1 := by
    rw [show ((M.det : ℤ) : ZMod 2) = Int.castRingHom (ZMod 2) M.det from rfl,
      RingHom.map_det (Int.castRingHom (ZMod 2))]
    have zero : ((2 ^ q : ℤ) : ZMod 2) = 0 := by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hq
      push_cast
      rw [pow_add, pow_one, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
      ext i j
      simp [hM, Matrix.one_apply, zero]
    rw [this, Matrix.det_one]
  rw [whole, show M.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M from rfl,
    ← RingHom.map_det]
  intro zero
  have : M.det = 0 := by simpa using zero
  rw [this, Int.cast_zero] at odd
  exact zero_ne_one odd

/-- **Rank under a divisible error.** If `Y = Z + G` and every entry of `G` is a whole multiple of
`2 ^ q` with `q ≥ 1`, then the rank of `Z` across the cut is at least that of `Y`. -/
theorem rank_ge_of_divisible (P : Labels V L) (S : Finset V) {q : ℕ} (hq : 1 ≤ q)
    (Z G : (∀ v, P.Output v) → ℝ) (sum : labelProduct P = Z + G)
    (hG : ∀ i, ∃ k : ℤ, G i = 2 ^ q * k) : cutRank S (labelProduct P) ≤ cutRank S Z := by
  let g : Inner P S := firstInner
  let h : Outer P S := firstOuter
  -- On one identity block, `Z₀ = I - G₀`.
  have part : block Z g h = 1 - block G g h := by
    rw [← block_labelProduct g h, sum]
    ext x y
    simp [block, flattening]
  have unit : IsUnit (block Z g h) := by
    rw [Matrix.isUnit_iff_isUnit_det, part]
    exact (det_ne_zero_of_even hq _ fun x y => hG _).isUnit
  rw [cutRank_labelProduct, ← Matrix.rank_of_isUnit _ unit]
  exact rank_block_le Z g h

/-- **A large even error.** This matrix differs from `I₂` by even numbers, and its determinant is
`947`. -/
theorem large_even_error :
    (!![101, -6; 40, 7] : Matrix (Fin 2) (Fin 2) ℝ) - 1 = (2 : ℝ) • !![50, -3; 20, 3] ∧
      (!![101, -6; 40, 7] : Matrix (Fin 2) (Fin 2) ℝ).det = 947 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_two_of]
    norm_num

end Divisible

/-! ## A small error -/

section Small

variable {P : Labels V L} {S : Finset V}

/-- The blocks have no entry in common, so their squared norms add up to at most `‖E‖²`. -/
theorem sum_frobeniusSq_block_le (E : (∀ v, P.Output v) → ℝ) :
    ∑ p : Inner P S × Outer P S, frobeniusSq (block E p.1 p.2) ≤ tensorNorm E ^ 2 := by
  classical
  rw [← frobeniusNorm_flattening S, frobeniusNorm_sq]
  let f : (∀ v : {v // v ∈ S}, P.Output v) × (∀ v : {v // v ∉ S}, P.Output v) → ℝ :=
    fun c => flattening S E c.1 c.2 ^ 2
  let φ : (Inner P S × Cross P S) × (Outer P S × Cross P S) →
      (∀ v : {v // v ∈ S}, P.Output v) × (∀ v : {v // v ∉ S}, P.Output v) :=
    fun p => (row p.1.1 p.1.2, col p.2.1 p.2.2)
  have injective : Function.Injective φ := fun p p' e =>
    Prod.ext (row_injective (Prod.ext_iff.mp e).1) (col_injective (Prod.ext_iff.mp e).2)
  calc ∑ p : Inner P S × Outer P S, frobeniusSq (block E p.1 p.2)
      = ∑ p, f (φ p) := by
        simp only [frobeniusSq, Real.norm_eq_abs, sq_abs, block, Matrix.submatrix_apply, f, φ,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ c ∈ Finset.univ.image φ, f c := (Finset.sum_image fun p _ p' _ e => injective e).symm
    _ ≤ ∑ c, f c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _
    _ = _ := Fintype.sum_prod_type _

/-- **A block with a small error.** If `‖E‖ ≤ ε ‖Y‖`, some identity block `(g, h)` has an error of
squared norm at most `ε² r`. The text assumes `ε ≥ 0`; the proof does not need it. -/
theorem exists_good_block (P : Labels V L) (S : Finset V) (E : (∀ v, P.Output v) → ℝ) {ε : ℝ}
    (small : tensorNorm E ≤ ε * tensorNorm (labelProduct P)) :
    ∃ (g : Inner P S) (h : Outer P S),
      frobeniusSq (block E g h) ≤ ε ^ 2 * cutRank S (labelProduct P) := by
  have squares : tensorNorm E ^ 2 ≤ ε ^ 2 * tensorNorm (labelProduct P) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  have total : ∑ p : Inner P S × Outer P S, frobeniusSq (block E p.1 p.2) ≤
      ∑ _p : Inner P S × Outer P S, ε ^ 2 * cutRank S (labelProduct P) := by
    refine (sum_frobeniusSq_block_le E).trans (squares.trans (le_of_eq ?_))
    rw [tensorNorm_labelProduct_sq (S := S), cutRank_labelProduct, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le
    ⟨(firstInner, firstOuter), Finset.mem_univ _⟩ total
  exact ⟨p.1, p.2, hp⟩

/-- **Rank under a small error.** If `Y = Z + E` and `‖E‖ ≤ ε ‖Y‖`, the rank of `Z` across the cut
is at least `(1 - ε²) r`. -/
theorem rank_ge_of_small (P : Labels V L) (S : Finset V) (Z E : (∀ v, P.Output v) → ℝ)
    (sum : labelProduct P = Z + E) {ε : ℝ}
    (small : tensorNorm E ≤ ε * tensorNorm (labelProduct P)) :
    (1 - ε ^ 2) * cutRank S (labelProduct P) ≤ cutRank S Z := by
  obtain ⟨g, h, good⟩ := exists_good_block P S E small
  have part : block Z g h = 1 - block E g h := by
    rw [← block_labelProduct g h, sum]
    ext x y
    simp [block, flattening]
  have perturbed := card_sub_frobeniusSq_le_rank (block E g h)
  rw [← part, ← cutRank_labelProduct (P := P) (S := S)] at perturbed
  have := rank_block_le Z g h
  have : ((block Z g h).rank : ℝ) ≤ cutRank S Z := by exact_mod_cast this
  linarith

end Small

end ATG.Tensor.TwoErrors
