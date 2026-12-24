import ATG.Tensor.Cuts
import ATG.Tensor.RankStability
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities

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

omit [DecidableEq L] in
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
  have square : ∀ a b,
      flattening S (labelProduct P) a b ^ 2 = flattening S (labelProduct P) a b := by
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

/-- A rank of at least one: a matrix with a nonzero entry. -/
theorem one_le_rank_of_entry {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (i : m) (j : n)
    (h : M i j = 1) : 1 ≤ M.rank := by
  have bound := Matrix.rank_submatrix_le M (fun _ : Unit => i) (fun _ : Unit => j)
  have one : M.submatrix (fun _ : Unit => i) (fun _ : Unit => j) = 1 := by
    ext; simp [h]
  rwa [one, Matrix.rank_one, Fintype.card_unit] at bound

/-! ### Deleting labels -/

section Deleted

variable {d k : ℕ}

/-- The constant pattern with label `l`. -/
def constant {W : Type} (l : Fin d) : W → Fin d := fun _ => l

omit [Fintype V] in
theorem constant_injective {W : Type} [Nonempty W] :
    Function.Injective (constant (d := d) (W := W)) := fun _ _ e =>
  congrFun e (Classical.arbitrary W)

omit [Fintype V] [DecidableEq V] in
/-- The patterns in which all sites agree are the constant ones. -/
theorem all_equal_iff (i : V → Fin d) (v₀ : V) :
    (∀ v w, i v = i w) ↔ i = constant (i v₀) :=
  ⟨fun h => funext fun v => h v v₀, fun h v w => by rw [h]; rfl⟩

/-- The labels that are kept, as labels with `d - k` values. -/
def kept (_hk : k ≤ d) (l : Fin (d - k)) : Fin d := Fin.castLE (Nat.sub_le d k) l

/-- The tensor that keeps the first `d - k` labels of the shared label. -/
noncomputable def deleted (d k : ℕ) : (V → Fin d) → ℝ :=
  open Classical in fun i => if (∀ v w, i v = i w) ∧ ∀ v, (i v : ℕ) < d - k then 1 else 0

/-- The constant patterns of the kept labels. -/
noncomputable def keptRows (hk : k ≤ d) (S : Finset V) (a : {v // v ∈ S} → Fin d)
    (l : Fin (d - k)) : ℝ :=
  open Classical in if a = constant (kept hk l) then 1 else 0

/-- The same for the columns. -/
noncomputable def keptCols (hk : k ≤ d) (S : Finset V) (b : {v // v ∉ S} → Fin d)
    (l : Fin (d - k)) : ℝ :=
  open Classical in if b = constant (kept hk l) then 1 else 0

theorem kept_injective (hk : k ≤ d) : Function.Injective (kept hk) :=
  Fin.castLE_injective (Nat.sub_le d k)

/-- An entry of the flattening of the kept labels. -/
theorem flattening_deleted (hk : k ≤ d) {S : Finset V} (inside : S.Nonempty)
    (outside : ∃ v, v ∉ S) (a : {v // v ∈ S} → Fin d) (b : {v // v ∉ S} → Fin d) :
    flattening S (deleted d k) a b =
      if ∃ l, a = constant (kept hk l) ∧ b = constant (kept hk l) then 1 else 0 := by
  obtain ⟨s, hs⟩ := inside
  obtain ⟨u, hu⟩ := outside
  unfold flattening deleted
  congr 1
  apply propext
  constructor
  · rintro ⟨equal, small⟩
    let l : Fin (d - k) := ⟨(joinLabels (O := fun _ : V => Fin d) S a b s : ℕ), small s⟩
    refine ⟨l, funext fun v => ?_, funext fun v => ?_⟩
    · have := equal v s
      rw [joinLabels_mem (O := fun _ : V => Fin d) S a b v] at this
      exact this.trans (Fin.ext rfl)
    · have := equal v s
      rw [joinLabels_notMem (O := fun _ : V => Fin d) S a b v] at this
      exact this.trans (Fin.ext rfl)
  · rintro ⟨l, rfl, rfl⟩
    have value : ∀ v, joinLabels (O := fun _ : V => Fin d) S (constant (kept hk l))
        (constant (kept hk l)) v = kept hk l := by
      intro v
      by_cases hv : v ∈ S
      · exact joinLabels_mem (O := fun _ : V => Fin d) S _ _ ⟨v, hv⟩
      · exact joinLabels_notMem (O := fun _ : V => Fin d) S _ _ ⟨v, hv⟩
    refine ⟨fun v w => by rw [value, value], fun v => ?_⟩
    rw [value]
    exact l.2

/-- **Deleting labels.** Keep the first `d - k` labels of `Δ_n(d)`. Then `‖Y - Z‖² = k` and
`‖Y‖² = d`, so `ε² = k/d`, and across every cut with sites on both sides the rank of `Z` is
`d - k = (1 - ε²) d`. -/
theorem deleted_labels (hk : k ≤ d) {S : Finset V} (inside : S.Nonempty)
    (outside : ∃ v, v ∉ S) :
    tensorNorm (fun i => sharedLabel V ℝ d i - deleted d k i) ^ 2 = k ∧
      tensorNorm (sharedLabel V ℝ d) ^ 2 = d ∧
      tensorNorm (fun i => sharedLabel V ℝ d i - deleted d k i) ^ 2 =
        (k / d : ℝ) * tensorNorm (sharedLabel V ℝ d) ^ 2 ∧
      cutRank S (deleted (V := V) d k) = d - k ∧
      ((cutRank S (deleted (V := V) d k) : ℕ) : ℝ) = (1 - k / d) * d := by
  classical
  obtain ⟨s, hs⟩ := inside
  have : Nonempty V := ⟨s⟩
  -- Count the constant patterns.
  have count : ∀ p : Fin d → Prop, [DecidablePred p] →
      ∑ i : V → Fin d, (if ∃ l, p l ∧ i = constant l then (1 : ℝ) else 0) =
        (Finset.univ.filter p).card := by
    intro p _
    rw [Finset.sum_boole]
    congr 1
    rw [show (Finset.univ.filter fun i : V → Fin d => ∃ l, p l ∧ i = constant l) =
      (Finset.univ.filter p).image constant by ext; simp [eq_comm]]
    exact Finset.card_image_of_injective _ constant_injective
  have shared : ∀ i : V → Fin d,
      sharedLabel V ℝ d i = if ∃ l, True ∧ i = constant l then 1 else 0 := by
    intro i
    unfold sharedLabel
    congr 1
    exact propext ⟨fun h => ⟨i s, trivial, (all_equal_iff i s).mp h⟩,
      fun ⟨l, _, e⟩ v w => by rw [e]; rfl⟩
  have difference : ∀ i : V → Fin d, sharedLabel V ℝ d i - deleted d k i =
      if ∃ l : Fin d, d - k ≤ (l : ℕ) ∧ i = constant l then 1 else 0 := by
    intro i
    simp only [sharedLabel, deleted]
    by_cases h : ∀ v w, i v = i w
    · have e := (all_equal_iff i s).mp h
      by_cases small : (i s : ℕ) < d - k
      · rw [ite_eq_left h, ite_eq_left ⟨h, fun v => by rw [e]; exact small⟩, ite_eq_right]
        · norm_num
        rintro ⟨l, large, rfl⟩
        exact absurd small (by simp [constant]; omega)
      · rw [ite_eq_left h, ite_eq_right fun hz => small (hz.2 s), ite_eq_left ⟨i s, by omega, e⟩]
        norm_num
    · rw [ite_eq_right h, ite_eq_right fun hz => h hz.1, ite_eq_right]
      · norm_num
      rintro ⟨l, -, rfl⟩
      exact h fun v w => rfl
  have square : ∀ x : ℝ, (x = 0 ∨ x = 1) → x ^ 2 = x := by
    rintro x (rfl | rfl) <;> norm_num
  have normY : tensorNorm (sharedLabel V ℝ d) ^ 2 = d := by
    rw [tensorNorm_sq]
    calc ∑ i, sharedLabel V ℝ d i ^ 2
        = ∑ i : V → Fin d, (if ∃ l, True ∧ i = constant l then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => by
            rw [square _ (by rw [shared i]; split_ifs <;> simp), shared]
      _ = d := (count fun _ => True).trans (by simp)
  have large : (Finset.univ.filter fun l : Fin d => d - k ≤ (l : ℕ)).card = k := by
    rw [← Finset.card_map Fin.valEmbedding]
    rw [show (Finset.univ.filter fun l : Fin d => d - k ≤ (l : ℕ)).map Fin.valEmbedding =
      Finset.Ico (d - k) d by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact ⟨hl, l.2⟩
        · rintro ⟨h₁, h₂⟩; exact ⟨⟨m, h₂⟩, h₁, rfl⟩]
    rw [Nat.card_Ico]
    omega
  have normE : tensorNorm (fun i => sharedLabel V ℝ d i - deleted d k i) ^ 2 = k := by
    rw [tensorNorm_sq]
    calc ∑ i, (sharedLabel V ℝ d i - deleted d k i) ^ 2
        = ∑ i : V → Fin d,
            (if ∃ l : Fin d, d - k ≤ (l : ℕ) ∧ i = constant l then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => by
            rw [square _ (by rw [difference i]; split_ifs <;> simp), difference]
      _ = k := (count fun l : Fin d => d - k ≤ (l : ℕ)).trans (by rw [large])
  -- The rank: the flattening factors through the kept labels and contains an identity matrix.
  have factor : flattening S (deleted (V := V) d k) =
      Matrix.of (fun a l => keptRows hk S a l) *
        (Matrix.of fun b l => keptCols hk S b l).transpose := by
    ext a b
    rw [flattening_deleted hk ⟨s, hs⟩ outside, Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply, keptRows, keptCols, ite_mul, one_mul,
      zero_mul]
    split_ifs with h
    · obtain ⟨l, rfl, rfl⟩ := h
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ ne
        rw [ite_eq_right]
        intro e
        exact ne (kept_injective hk (congrFun e ⟨s, hs⟩)).symm
      · simp
    · refine (Finset.sum_eq_zero fun l _ => ?_).symm
      split_ifs with ha hb
      · exact absurd ⟨l, ha, hb⟩ h
      · rfl
      · rfl
  have rank : cutRank S (deleted (V := V) d k) = d - k := by
    apply le_antisymm
    · rw [cutRank, factor]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (by simp))
    · have bound := Matrix.rank_submatrix_le (flattening S (deleted (V := V) d k))
        (fun l : Fin (d - k) => (constant (kept hk l) : ∀ v : {v // v ∈ S}, Fin d))
        (fun l : Fin (d - k) => (constant (kept hk l) : ∀ v : {v // v ∉ S}, Fin d))
      have one : (flattening S (deleted (V := V) d k)).submatrix
          (fun l : Fin (d - k) => (constant (kept hk l) : ∀ v : {v // v ∈ S}, Fin d))
          (fun l : Fin (d - k) => (constant (kept hk l) : ∀ v : {v // v ∉ S}, Fin d)) = 1 := by
        ext l m
        rw [Matrix.submatrix_apply, flattening_deleted hk ⟨s, hs⟩ outside, Matrix.one_apply]
        congr 1
        apply propext
        constructor
        · rintro ⟨n, e₁, e₂⟩
          exact (kept_injective hk (congrFun e₁ ⟨s, hs⟩)).trans
            (kept_injective hk (congrFun e₂ ⟨outside.choose, outside.choose_spec⟩)).symm
        · rintro rfl
          exact ⟨l, rfl, rfl⟩
      rwa [one, Matrix.rank_one, Fintype.card_fin] at bound
  refine ⟨normE, normY, ?_, rank, ?_⟩
  · rw [normE, normY]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain rfl : k = 0 := by omega
      simp
    · field_simp
  · rw [rank]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [Nat.cast_sub hk]
      field_simp

end Deleted

/-! ## Both errors -/

section BothErrors

/-- **Two errors that cooperate.** `I₂ = Z + G + E`, where `G` is even, `Z` has entries in
`2^(-1) ℤ`, and `‖E‖² = 1/4 = (1/8) ‖I₂‖²`. Yet `Z` has rank `1`. -/
theorem two_errors_example :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2; 1 / 2, 1] + !![0, -2; 0, 0] + !![0, 0; -1 / 2, 0] ∧
      (∀ i j, ∃ n : ℤ, (!![0, -2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j = 2 ^ 1 * n) ∧
      (∀ i j, ∃ n : ℤ, (!![1, 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j = n / 2 ^ 1) ∧
      frobeniusNorm (!![0, 0; -1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 / 4 ∧
      frobeniusNorm (!![0, 0; -1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
        1 / 8 * frobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 ∧
      (!![1, 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have normE : frobeniusNorm (!![0, 0; -1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 / 4 := by
    rw [frobeniusNorm_sq]
    simp [Fin.sum_univ_two]
    norm_num
  have normI : frobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 2 := by
    rw [frobeniusNorm_sq]
    norm_num [Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨?_, fun i j => ?_, fun i j => ?_, normE, by rw [normE, normI]; norm_num, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  · fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · -- The second row is half the first.
    have product : (!![1, 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.vecMulVec ![1, 1 / 2] ![1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
    refine le_antisymm ?_ (one_le_rank_of_entry _ 0 0 (by simp))
    rw [product]
    exact Matrix.rank_vecMulVec_le _ _

/-- The entries `2 ^ (q (j - i))` of the family of rank one. -/
noncomputable def rankOneMatrix (r q : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => (2 : ℝ) ^ ((q : ℤ) * ((j : ℕ) - (i : ℕ) : ℤ))

/-- The divisible part: the entries above the diagonal, with the opposite sign. -/
noncomputable def rankOneDivisible (r q : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => if i < j then -rankOneMatrix r q i j else 0

/-- The small part: the entries below the diagonal, with the opposite sign. -/
noncomputable def rankOneSmall (r q : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => if j < i then -rankOneMatrix r q i j else 0

/-- Below the diagonal the square of an entry is a power of `4 ^ (-q)`. -/
theorem rankOneMatrix_sq {r q : ℕ} {i j : Fin r} (h : j < i) :
    rankOneMatrix r q i j ^ 2 = (((4 : ℝ) ^ q)⁻¹) ^ ((i : ℕ) - j) := by
  have exponent : (q : ℤ) * ((j : ℕ) - (i : ℕ) : ℤ) = -((q * ((i : ℕ) - j) : ℕ) : ℤ) := by
    have : (j : ℕ) ≤ i := h.le
    push_cast [Nat.cast_sub this]
    ring
  rw [rankOneMatrix, exponent, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring_nf

/-- For each row, the squares below the diagonal add up to at most `1 / (4 ^ q - 1)`. -/
theorem row_sum_le {r q : ℕ} (hq : 1 ≤ q) (i : Fin r) :
    ∑ j : Fin r, (if j < i then rankOneMatrix r q i j ^ 2 else 0) ≤ 1 / (4 ^ q - 1) := by
  set x : ℝ := ((4 : ℝ) ^ q)⁻¹ with hx
  have four : (4 : ℝ) ≤ 4 ^ q := le_self_pow₀ (by norm_num) (by omega)
  have x_pos : 0 < x := by positivity
  have x_lt : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  calc ∑ j : Fin r, (if j < i then rankOneMatrix r q i j ^ 2 else 0)
      = ∑ j ∈ Finset.range r, (if j < (i : ℕ) then x ^ ((i : ℕ) - j) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if j < (i : ℕ) then x ^ ((i : ℕ) - j) else 0)]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < i
        · rw [ite_eq_left h, ite_eq_left (Fin.lt_def.mp h), rankOneMatrix_sq h]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.lt_def.mpr h')]
    _ = ∑ j ∈ Finset.range (i : ℕ), x ^ ((i : ℕ) - j) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    _ = ∑ j ∈ Finset.range (i : ℕ), x ^ (j + 1) := by
        rw [← Finset.sum_range_reflect (fun j => x ^ (j + 1))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 1
        omega
    _ = x * ((x ^ (i : ℕ) - 1) / (x - 1)) := by
        rw [← geom_sum_eq x_lt.ne, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ x * (1 / (1 - x)) := by
        refine mul_le_mul_of_nonneg_left ?_ x_pos.le
        have power : 0 ≤ x ^ (i : ℕ) := by positivity
        calc (x ^ (i : ℕ) - 1) / (x - 1) = (1 - x ^ (i : ℕ)) / (1 - x) := by
              rw [← neg_sub 1 (x ^ (i : ℕ)), ← neg_sub 1 x, neg_div_neg_eq]
          _ ≤ 1 / (1 - x) := div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = 1 / (4 ^ q - 1) := by
        rw [hx]
        field_simp

/-- **A family of rank one.** For `r ≥ 2` and `q ≥ 1`, the matrix with entries `2 ^ (q (j - i))` has
rank `1` and entries in `2 ^ (-b) ℤ` with `b = (r - 1) q`. Moreover `I = Z + G + E`, where the
entries of `G` lie in `2 ^ q ℤ` and `‖E‖² ≤ ε² r` with `ε² = 1 / (4 ^ q - 1)`. -/
theorem rank_one_family {r q : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q) :
    (rankOneMatrix r q).rank = 1 ∧
      (∀ i j, ∃ n : ℤ, rankOneMatrix r q i j = n / 2 ^ ((r - 1) * q)) ∧
      1 = rankOneMatrix r q + rankOneDivisible r q + rankOneSmall r q ∧
      (∀ i j, ∃ n : ℤ, rankOneDivisible r q i j = 2 ^ q * n) ∧
      frobeniusNorm (rankOneSmall r q) ^ 2 ≤ 1 / (4 ^ q - 1) * r := by
  have two : (2 : ℝ) ≠ 0 := by norm_num
  have diagonal : ∀ i, rankOneMatrix r q i i = 1 := by
    intro i
    simp [rankOneMatrix]
  refine ⟨?_, fun i j => ?_, ?_, fun i j => ?_, ?_⟩
  · -- Row `i` is `2 ^ (-q i)` times the first row.
    have product : rankOneMatrix r q = Matrix.vecMulVec (fun i : Fin r => (2 : ℝ) ^ (-(q * (i : ℕ) : ℤ)))
        (fun j : Fin r => (2 : ℝ) ^ ((q * (j : ℕ) : ℕ) : ℤ)) := by
      ext i j
      rw [Matrix.vecMulVec_apply, rankOneMatrix, ← zpow_add₀ two]
      congr 1
      push_cast
      ring
    refine le_antisymm ?_ (one_le_rank_of_entry _ ⟨0, by omega⟩ ⟨0, by omega⟩ (diagonal _))
    rw [product]
    exact Matrix.rank_vecMulVec_le _ _
  · have hi : (i : ℕ) ≤ r - 1 := by omega
    refine ⟨(2 ^ (q * (j : ℕ) + q * (r - 1 - i)) : ℕ), ?_⟩
    rw [eq_div_iff (by positivity), rankOneMatrix, ← zpow_natCast (2 : ℝ) ((r - 1) * q),
      ← zpow_add₀ two]
    push_cast
    rw [← zpow_natCast]
    congr 1
    push_cast [Nat.cast_sub hi, Nat.cast_sub (by omega : 1 ≤ r)]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, rankOneDivisible, rankOneSmall]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
      ring
    · simp [diagonal]
    · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      ring
  · unfold rankOneDivisible
    split_ifs with h
    · refine ⟨-((2 ^ (q * ((j : ℕ) - i - 1)) : ℕ) : ℤ), ?_⟩
      have hij : (i : ℕ) < j := h
      have key : (2 : ℝ) ^ ((q : ℤ) * ((j : ℕ) - (i : ℕ) : ℤ)) =
          2 ^ q * ((2 ^ (q * ((j : ℕ) - i - 1)) : ℕ) : ℝ) := by
        rw [← zpow_natCast (2 : ℝ) q]
        push_cast
        rw [← zpow_natCast, ← zpow_add₀ two]
        congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ (j : ℕ) - i), Nat.cast_sub (by omega : (i : ℕ) ≤ j)]
        ring
      rw [rankOneMatrix, key]
      push_cast
      ring
    · exact ⟨0, by simp⟩
  · rw [frobeniusNorm_sq]
    calc ∑ i, ∑ j, rankOneSmall r q i j ^ 2
        = ∑ i, ∑ j, (if j < i then rankOneMatrix r q i j ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          unfold rankOneSmall
          split_ifs <;> simp
      _ ≤ ∑ _i : Fin r, 1 / ((4 : ℝ) ^ q - 1) := Finset.sum_le_sum fun i _ => row_sum_le hq i
      _ = _ := by simp [mul_comm]

end BothErrors

/-! ## A minor cannot be too small -/

section MinorBelow

variable {m n : Type} [Fintype m] [Fintype n]

/-- The exponent `e(j) = q (s - j) - b j` in the proof of `minor_ge`. -/
def exponent (q b s j : ℕ) : ℤ := q * ((s : ℤ) - j) - b * j

/-- Taking a factor `2 ^ (-b)` out of each of `j` rows and a factor `2 ^ q` out of each of the
other `s - j` rows takes out `2 ^ e(j)` in all. -/
theorem prod_factors {s : ℕ} (q b : ℕ) (T : Finset (Fin s)) :
    ∏ i : Fin s, (if i ∈ T then ((2 : ℝ) ^ b)⁻¹ else 2 ^ q) = 2 ^ exponent q b s T.card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  have count := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin s => i ∈ T)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at count
  have exponent_eq : exponent q b s T.card =
      ((q * (Finset.univ.filter fun i : Fin s => i ∉ T).card : ℕ) : ℤ) - ((b * T.card : ℕ) : ℤ) := by
    have total : (s : ℤ) = T.card + (Finset.univ.filter fun i : Fin s => i ∉ T).card := by
      exact_mod_cast count.symm
    unfold exponent
    push_cast
    linear_combination (q : ℤ) * total
  rw [exponent_eq, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_mul, pow_mul, inv_pow,
    div_eq_mul_inv, mul_comm]

/-- If some rows of `P` are rows of `A` and there are more of them than the rank of `A`, then the
determinant of `P` is `0`. -/
theorem det_eq_zero_of_rank_lt {s : ℕ} (A P : Matrix (Fin s) (Fin s) ℝ) (T : Finset (Fin s))
    (rows : ∀ i ∈ T, P i = A i) (lt : A.rank < T.card) : P.det = 0 := by
  by_contra h
  have independent : LinearIndependent ℝ (fun i : T => A i) := by
    have := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (fun i : T => (i : Fin s))
      Subtype.val_injective
    convert this using 1
    funext i
    exact (rows i i.2).symm
  have rank : (A.submatrix (fun i : T => (i : Fin s)) id).rank = T.card := by
    rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe T]
    exact finrank_span_eq_card independent
  have := Matrix.rank_submatrix_le A (fun i : T => (i : Fin s)) id
  omega

/-- **A lower bound from divisibility.** Let the entries of `Z₀` lie in `2 ^ (-b) ℤ` and those of
`G₀` in `2 ^ q ℤ`. If a minor `D` of `Z₀ + G₀` of order `s` is not `0` and `rank Z₀ ≤ R ≤ s`, then
`|D| ≥ 2 ^ (q (s - R) - b R)`. The text assumes `q ≥ 1`; the proof does not need it. -/
theorem minor_ge {s : ℕ} (b q : ℕ) (Z₀ G₀ : Matrix m n ℝ)
    (hZ : ∀ i j, ∃ k : ℤ, Z₀ i j = k / 2 ^ b) (hG : ∀ i j, ∃ k : ℤ, G₀ i j = 2 ^ q * k)
    (ρ : Fin s ↪ m) (κ : Fin s ↪ n) (nonzero : ((Z₀ + G₀).submatrix ρ κ).det ≠ 0)
    {R : ℕ} (rank : Z₀.rank ≤ R) (le : R ≤ s) :
    (2 : ℝ) ^ exponent q b s R ≤ |((Z₀ + G₀).submatrix ρ κ).det| := by
  choose kZ hkZ using hZ
  choose kG hkG using hG
  set A := Z₀.submatrix ρ κ with hA
  set C := G₀.submatrix ρ κ with hC
  -- The matrix with the rows in `T` from `Z₀` and the other rows from `G₀`.
  let P : Finset (Fin s) → Matrix (Fin s) (Fin s) ℝ :=
    fun T => Matrix.of (T.piecewise (fun i => A i) fun i => C i)
  -- Expand the determinant by linearity in each row, taking the row from `Z₀` or from `G₀`.
  have expand : ((Z₀ + G₀).submatrix ρ κ).det = ∑ T : Finset (Fin s), (P T).det :=
    (Matrix.detRowAlternating (n := Fin s) (R := ℝ)).map_add_univ A C
  -- Each term is a whole multiple of `2 ^ e(R)`.
  have term : ∀ T : Finset (Fin s),
      ∃ k : ℤ, (P T).det = 2 ^ exponent q b s R * k := by
    intro T
    by_cases large : R < T.card
    · -- More than `R` rows from `Z₀` are dependent.
      refine ⟨0, ?_⟩
      rw [Int.cast_zero, mul_zero]
      exact det_eq_zero_of_rank_lt A _ T (fun i hi => by simp [P, hi])
        (lt_of_le_of_lt ((Matrix.rank_submatrix_le Z₀ ρ κ).trans rank) large)
    · -- Take the factors out of the rows: a matrix with whole entries remains.
      push Not at large
      let N : Matrix (Fin s) (Fin s) ℤ :=
        fun i j => if i ∈ T then kZ (ρ i) (κ j) else kG (ρ i) (κ j)
      have scaled : P T = Matrix.of fun i j =>
          (if i ∈ T then ((2 : ℝ) ^ b)⁻¹ else 2 ^ q) * ((N i j : ℤ) : ℝ) := by
        ext i j
        by_cases hi : i ∈ T
        · simp [P, hi, N, hA, hkZ, div_eq_inv_mul]
        · simp [P, hi, N, hC, hkG]
      have cast : (Matrix.of fun i j => ((N i j : ℤ) : ℝ)).det = ((N.det : ℤ) : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) N).symm
      -- Since `e` decreases, `2 ^ e(j)` is a multiple of `2 ^ e(R)` for `j ≤ R`.
      have shift : exponent q b s T.card =
          exponent q b s R + (((q + b) * (R - T.card) : ℕ) : ℤ) := by
        unfold exponent
        push_cast [Nat.cast_sub large]
        ring
      refine ⟨N.det * 2 ^ ((q + b) * (R - T.card)), ?_⟩
      rw [scaled, Matrix.det_mul_row, prod_factors, cast, shift, zpow_add₀ two_ne_zero,
        zpow_natCast]
      push_cast
      ring
  choose k hk using term
  have whole : ((Z₀ + G₀).submatrix ρ κ).det =
      2 ^ exponent q b s R * ((∑ T, k T : ℤ) : ℝ) := by
    rw [expand, Finset.sum_congr rfl fun T _ => hk T, ← Finset.mul_sum]
    push_cast
    rfl
  -- A nonzero whole multiple of `2 ^ e(R)` is at least `2 ^ e(R)`.
  have K_ne : (∑ T, k T : ℤ) ≠ 0 := by
    intro zero
    apply nonzero
    rw [whole, zero, Int.cast_zero, mul_zero]
  have one_le : (1 : ℝ) ≤ |((∑ T, k T : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs K_ne
  have positive : (0 : ℝ) < 2 ^ exponent q b s R := zpow_pos two_pos _
  rw [whole, abs_mul, abs_of_pos positive]
  exact le_mul_of_one_le_right positive.le one_le

end MinorBelow

/-! ## A minor cannot be too large -/

section MinorAbove

/-- **Determinant and norm.** For a real `s × s` matrix with `s ≥ 1`,
`|det M| ≤ (‖M‖_F / √s) ^ s`. The proof uses the singular values: their squares are the
eigenvalues of `Mᵀ M`, their product is `|det M|` and the sum of their squares is `‖M‖_F²`. -/
theorem abs_det_le {s : ℕ} (hs : 1 ≤ s) (M : Matrix (Fin s) (Fin s) ℝ) :
    |M.det| ≤ (frobeniusNorm M / √s) ^ s := by
  have psd := Matrix.posSemidef_conjTranspose_mul_self M
  -- The squares `σᵢ²` of the singular values: the eigenvalues of `Mᵀ M`.
  set σsq := psd.1.eigenvalues with hσsq
  have nonneg : ∀ i, 0 ≤ σsq i := psd.eigenvalues_nonneg
  have det_sq : M.det ^ 2 = ∏ i, σsq i := by
    have product := psd.1.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at product
    simpa [sq] using product
  have norm_sq : frobeniusNorm M ^ 2 = ∑ i, σsq i := by
    have trace := psd.1.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at trace
    rw [frobeniusNorm_sq, ← hσsq, ← trace, Matrix.trace, Finset.sum_comm]
    simp [Matrix.mul_apply, sq]
  -- The inequality of the means for the numbers `σᵢ²`.
  have s_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have means : ∏ i, σsq i ≤ ((∑ i, σsq i) / s) ^ s := by
    have := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) σsq
      (fun _ _ => zero_le_one) (by simp [s_pos]) (fun i _ => nonneg i)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    rw [Real.rpow_inv_le_iff_of_pos (Finset.prod_nonneg fun i _ => nonneg i)
      (div_nonneg (Finset.sum_nonneg fun i _ => nonneg i) s_pos.le) s_pos,
      Real.rpow_natCast] at this
    exact this
  -- Raise both sides to the power `s / 2`.
  have bound : M.det ^ 2 ≤ ((frobeniusNorm M / √s) ^ s) ^ 2 := by
    rw [det_sq, ← pow_mul, mul_comm, pow_mul, div_pow, Real.sq_sqrt s_pos.le, norm_sq]
    exact means
  rw [← sq_abs] at bound
  exact (pow_le_pow_iff_left₀ (abs_nonneg _)
    (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _) two_ne_zero).mp bound

/-- The Frobenius norm of a part of a matrix is at most that of the matrix. -/
theorem frobeniusNorm_submatrix_le {m n k l : Type} [Fintype m] [Fintype n] [Fintype k]
    [Fintype l] (M : Matrix m n ℝ) (ρ : k ↪ m) (κ : l ↪ n) :
    frobeniusNorm (M.submatrix ρ κ) ≤ frobeniusNorm M := by
  classical
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  calc ∑ i, ∑ j, M.submatrix ρ κ i j ^ 2
      = ∑ a ∈ Finset.univ.map ρ, ∑ b ∈ Finset.univ.map κ, M a b ^ 2 := by
        simp [Finset.sum_map]
    _ ≤ ∑ a ∈ Finset.univ.map ρ, ∑ b, M a b ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ a, ∑ b, M a b ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Frobenius norm is the norm of the Frobenius normed group. -/
theorem frobeniusNorm_eq_norm {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  rw [Matrix.frobenius_norm_def, frobeniusNorm, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_sub_le {m n : Type} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    frobeniusNorm (M - N) ≤ frobeniusNorm M + frobeniusNorm N := by
  let _ := @Matrix.frobeniusSeminormedAddCommGroup m n ℝ _ _ _
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact norm_sub_le M N

/-- A part of the identity matrix of order `s` has at most one `1` in each row, so its norm is at
most `√s`. -/
theorem frobeniusNorm_one_submatrix_le {m : Type} [Fintype m] [DecidableEq m] {s : ℕ}
    (ρ κ : Fin s ↪ m) : frobeniusNorm ((1 : Matrix m m ℝ).submatrix ρ κ) ≤ √s := by
  classical
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  calc ∑ i, ∑ j, (1 : Matrix m m ℝ).submatrix ρ κ i j ^ 2
      = ∑ i : Fin s, ((Finset.univ.filter fun j => ρ i = κ j).card : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.submatrix_apply, Matrix.one_apply]
        split_ifs <;> norm_num
    _ ≤ ∑ _i : Fin s, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have one : (Finset.univ.filter fun j => ρ i = κ j).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha c hc => by
            simp only [Finset.mem_filter] at ha hc
            exact κ.injective (ha.2.symm.trans hc.2)
        exact_mod_cast one
    _ = s := by simp

/-- **An upper bound from size.** If `‖E₀‖_F ≤ ε √r` for a real `r × r` matrix `E₀`, then every
minor `D` of `I_r - E₀` of order `s ≥ 1` satisfies `|D| ≤ (1 + ε √(r/s)) ^ s`. The text assumes
`ε ≥ 0`; the proof does not need it. -/
theorem minor_le {m : Type} [Fintype m] [DecidableEq m] (E₀ : Matrix m m ℝ) {ε : ℝ}
    (small : frobeniusNorm E₀ ≤ ε * √(Fintype.card m)) {s : ℕ} (hs : 1 ≤ s) (ρ κ : Fin s ↪ m) :
    |((1 - E₀).submatrix ρ κ).det| ≤ (1 + ε * √(Fintype.card m / s)) ^ s := by
  set M := (1 - E₀).submatrix ρ κ
  have s_pos : (0 : ℝ) < √s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  -- By the triangle inequality, `‖M‖_F ≤ √s + ε √r`.
  have norm : frobeniusNorm M ≤ √s + ε * √(Fintype.card m) := by
    have split : M = (1 : Matrix m m ℝ).submatrix ρ κ - E₀.submatrix ρ κ :=
      Matrix.submatrix_sub _ _ _ _
    rw [split]
    exact (frobeniusNorm_sub_le _ _).trans (add_le_add (frobeniusNorm_one_submatrix_le ρ κ)
      ((frobeniusNorm_submatrix_le E₀ ρ κ).trans small))
  -- Divide by `√s` and use `abs_det_le`.
  have divided : frobeniusNorm M / √s ≤ 1 + ε * √(Fintype.card m / s) := by
    rw [Real.sqrt_div' _ (Nat.cast_nonneg s), div_le_iff₀ s_pos]
    calc frobeniusNorm M ≤ √s + ε * √(Fintype.card m) := norm
      _ = (1 + ε * (√(Fintype.card m) / √s)) * √s := by field_simp
  exact (abs_det_le hs M).trans (pow_le_pow_left₀
    (div_nonneg (Real.sqrt_nonneg _) s_pos.le) divided s)

end MinorAbove

end ATG.Tensor.TwoErrors
