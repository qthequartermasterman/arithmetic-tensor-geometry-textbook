import ATG.Tensor.ManyCopies

/-!
# Three halves is never attained

For `q ≥ 2`, no network realizes the shared label at cost exactly `(3/2) log₂ q`. The
argument follows chapter 4:

1. At that cost all three cut bounds are equalities, so the three wires have one common
   dimension `n`, with `n² = q`.
2. The flattenings of the shared label at `B` and `C` factor through the site matrices `b`
   and `c`, so these have rank `q`. They are square once the pairs of wire values are
   numbered, and therefore invertible.
3. Fix one label of `A`. The slice of the shared label has rank `1`. In the network it is
   `b Z cᵀ`, where `Z` consists of `n` copies of a matrix `X`. So `1 = n · rank X`, which is
   impossible for `n ≥ 2`.

## Sources

The argument is arranged for this book. The chapter credits a stronger bound,
`q ≤ ⌈3n²/4⌉`, which implies the result, to S. Kopparty, G. Moshkovitz and J. Zuiddam,
*Geometric Rank of Tensors and Subrank of Matrix Multiplication*, Discrete Analysis 2023:1,
Theorem 6.1 and Remark 6.2, <https://doi.org/10.19086/da.73322>. It is not formalized here.

No upstream code is copied. `rank_diagonalCopies` computes a rank from the product of the
ranges of the blocks. The same idea is used for two blocks by
`OAI.LinearAlgebra.SpectralBooks.rank_fromBlocks_diagonal` in
`lean/OAI/LinearAlgebra/SpectralBooks/BlockDiagRank.lean` of openai/math (Apache-2.0, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`).
-/

open scoped BigOperators

namespace ATG.Tensor.ManyCopies

open ATG.Tensor.ExactNetwork

/-! ## Copies of a matrix along the diagonal -/

section Slice

variable {K : Type} [Field K]

/-- The matrix obtained by fixing the index of site `A`. -/
def sliceA {A B C : Type} (T : A → B → C → K) (i : A) : Matrix B C K := fun j k => T i j k

/-- The matrix `Z` of the proof: one copy of `X` for each value of the wire `BC`, along the
diagonal, and zeros elsewhere. -/
def diagonalCopies {AB AC : Type} (BC : Type) [DecidableEq BC] (X : Matrix AB AC K) :
    Matrix (AB × BC) (AC × BC) K :=
  fun s t => if s.2 = t.2 then X s.1 t.1 else 0

/-- Fixing a label of `A` leaves the matrix product `b Z cᵀ`. -/
theorem sliceA_contract {A B C AB AC BC : Type} [Fintype AB] [Fintype AC] [Fintype BC]
    [DecidableEq BC] (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) (i : A) :
    sliceA (contract a b c) i =
      b * diagonalCopies BC (fun x y => a i (x, y)) * c.transpose := by
  ext j k
  simp only [sliceA, contract, Matrix.mul_apply, diagonalCopies, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- The copies act on separate coordinates, so the rank of `Z` is the number of copies times
the rank of `X`. -/
theorem rank_diagonalCopies {AB AC BC : Type} [Fintype AC] [Fintype AB] [Fintype BC]
    [DecidableEq BC] (X : Matrix AB AC K) :
    (diagonalCopies BC X).rank = Fintype.card BC * X.rank := by
  -- Assemble one vector in the range of `X` for each copy into one vector.
  let assemble : (BC → LinearMap.range X.mulVecLin) →ₗ[K] (AB × BC → K) :=
    { toFun := fun g s => (g s.2 : AB → K) s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have injective : Function.Injective assemble := by
    intro g h equal
    funext z
    ext x
    exact congrFun equal (x, z)
  have value : ∀ (v : AC × BC → K) (s : AB × BC),
      (diagonalCopies BC X).mulVec v s = X.mulVec (fun y => v (y, s.2)) s.1 := by
    intro v s
    simp [Matrix.mulVec, dotProduct, diagonalCopies, Fintype.sum_prod_type]
  have range : LinearMap.range (diagonalCopies BC X).mulVecLin = LinearMap.range assemble := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun z => ⟨_, ⟨fun y => v (y, z), rfl⟩⟩, ?_⟩
      funext s
      exact (value v s).symm
    · rintro ⟨g, rfl⟩
      choose v hv using fun z => (g z).2
      refine ⟨fun t => v t.2 t.1, ?_⟩
      funext s
      exact (value _ s).trans (congrFun (hv s.2) s.1)
  rw [Matrix.rank, range, LinearMap.finrank_range_of_inj injective, Module.finrank_pi_fintype]
  simp [Matrix.rank]

/-! ## Site matrices of full rank -/

/-- A square matrix of full rank is invertible. -/
theorem isUnit_of_rank_eq_card {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (h : M.rank = Fintype.card n) : IsUnit M := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  have top : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact h
  exact LinearMap.range_eq_top.mp top

/-- Multiplying by a site matrix of rank `q` does not change the rank, if there are exactly
`q` pairs of wire values. Numbering the pairs makes the site matrix square and invertible. -/
theorem rank_mul_eq_of_full_rank {q : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (b : Matrix (Fin q) m K) (hb : b.rank = q) (hm : Fintype.card m = q) (Z : Matrix m n K) :
    (b * Z).rank = Z.rank := by
  let e : Fin q ≃ m := (Fintype.equivFinOfCardEq hm).symm
  have unit : IsUnit (b.submatrix id e) := by
    apply isUnit_of_rank_eq_card
    rw [show b.submatrix id e = b.submatrix (Equiv.refl _) e from rfl, Matrix.rank_submatrix, hb,
      Fintype.card_fin]
  have renamed : b * Z = b.submatrix id e * Z.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [renamed, Matrix.rank_mul_eq_right_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp unit)]
  exact Matrix.rank_submatrix Z e (Equiv.refl _)

section Square

variable {q : ℕ} {AB AC BC : Type} [Fintype AB] [Fintype AC] [Fintype BC]
  {a : Matrix (Fin q) (AB × AC) K} {b : Matrix (Fin q) (AB × BC) K}
  {c : Matrix (Fin q) (AC × BC) K}

/-- The flattening at `B` is `b` times another matrix, once the network is redrawn with `B`
first. It has rank `q`, so `b` has rank `q`. -/
theorem rank_siteB (h : contract a b c = sharedLabel q) : b.rank = q := by
  refine le_antisymm (by simpa using b.rank_le_card_height) ?_
  have factor := (flattenB_contract_eq a b c).trans (flattenA_contract_eq_mul _ _ _)
  rw [h] at factor
  calc q = (flattenB (sharedLabel (K := K) q)).rank := (rank_flattenB_sharedLabel q).symm
    _ ≤ b.rank := factor ▸ Matrix.rank_mul_le_left _ _

/-- The same argument at `C`, after redrawing the network. -/
theorem rank_siteC (h : contract a b c = sharedLabel q) : c.rank = q := by
  refine le_antisymm (by simpa using c.rank_le_card_height) ?_
  have factor := (flattenC_contract_eq a b c).trans (flattenA_contract_eq_mul _ _ _)
  rw [h] at factor
  calc q = (flattenC (sharedLabel (K := K) q)).rank := (rank_flattenC_sharedLabel q).symm
    _ ≤ c.rank := factor ▸ Matrix.rank_mul_le_left _ _

/-- Fixing one label of the shared label leaves a single nonzero entry, so the rank is `1`. -/
theorem rank_sliceA_sharedLabel (i : Fin q) :
    (sliceA (sharedLabel (K := K) q) i).rank = 1 := by
  have single : sliceA (sharedLabel (K := K) q) i =
      Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) := by
    ext j k
    simp only [sliceA, sharedLabel, Matrix.vecMulVec_apply, Pi.single_apply]
    split_ifs <;> simp_all
  refine le_antisymm (single ▸ Matrix.rank_vecMulVec_le _ _) ?_
  have entry : (sliceA (sharedLabel (K := K) q) i).submatrix (fun _ : Unit => i)
      (fun _ : Unit => i) = 1 := by
    ext; simp [sliceA, sharedLabel]
  have bound := Matrix.rank_submatrix_le (sliceA (sharedLabel (K := K) q) i)
    (fun _ : Unit => i) (fun _ : Unit => i)
  rwa [entry, Matrix.rank_one, Fintype.card_unit] at bound

/-- If the wires at `B` and at `C` have exactly `q` pairs of values, then the wire `BC` has
dimension one. The slice at a label of `A` has rank `1`, and in the network its rank is
`|BC| · rank X`. -/
theorem card_eq_one_of_square (hq : 1 ≤ q) (h : contract a b c = sharedLabel q)
    (hB : Fintype.card AB * Fintype.card BC = q) (hC : Fintype.card AC * Fintype.card BC = q) :
    Fintype.card BC = 1 := by
  classical
  let i : Fin q := ⟨0, hq⟩
  let X : Matrix AB AC K := fun x y => a i (x, y)
  have ranks : 1 = Fintype.card BC * X.rank := by
    calc 1 = (sliceA (contract a b c) i).rank := by rw [h, rank_sliceA_sharedLabel]
      _ = (b * (diagonalCopies BC X * c.transpose)).rank := by
          rw [sliceA_contract, Matrix.mul_assoc]
      _ = (diagonalCopies BC X * c.transpose).rank :=
          rank_mul_eq_of_full_rank b (rank_siteB h) (by rw [Fintype.card_prod, hB]) _
      _ = (c * (diagonalCopies BC X).transpose).rank := by
          rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (diagonalCopies BC X).rank := by
          rw [rank_mul_eq_of_full_rank c (rank_siteC h) (by rw [Fintype.card_prod, hC]),
            Matrix.rank_transpose]
      _ = Fintype.card BC * X.rank := rank_diagonalCopies X
  exact Nat.eq_one_of_mul_eq_one_right ranks.symm

end Square

/-! ## Equality in the cost bound -/

/-- Cost exactly `(3/2) log₂ q` makes all three cut bounds equalities. -/
theorem cuts_tight {q x y z : ℕ} (hq : 1 ≤ q) (h : Realizes K q x y z)
    (exact_cost : cost x y z = 3 / 2 * Real.logb 2 q) :
    x * y = q ∧ x * z = q ∧ y * z = q := by
  obtain ⟨hx, hy, hz⟩ := h.pos hq
  obtain ⟨hA, hB, hC⟩ := h.cut_bounds
  have product : (x * y * z) ^ 2 = q ^ 3 := by
    have logs : Real.logb 2 (((x * y * z : ℕ) : ℝ) ^ 2) = Real.logb 2 ((q : ℝ) ^ 3) := by
      rw [Real.logb_pow, Real.logb_pow, ← cost_eq_logb hx hy hz, exact_cost]
      push_cast
      ring
    have := Real.logb_injOn_pos (b := 2) (by norm_num)
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) logs
    exact_mod_cast this
  have total : (x * y) * (x * z) * (y * z) = q * q * q := by
    calc (x * y) * (x * z) * (y * z) = (x * y * z) ^ 2 := by ring
      _ = q * q * q := by rw [product]; ring
  refine ⟨?_, ?_, ?_⟩ <;> by_contra different
  · have strict : q < x * y := lt_of_le_of_ne hA (Ne.symm different)
    have := Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le strict hB (by omega)) hC
      (by omega)
    omega
  · have strict : q < x * z := lt_of_le_of_ne hB (Ne.symm different)
    have := Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt hA strict (by omega)) hC
      (by omega)
    omega
  · have strict : q < y * z := lt_of_le_of_ne hC (Ne.symm different)
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul hA hB) strict (by positivity)
    omega

/-- Three equal products of pairs force equal wires: `x = y = z = n` with `n² = q`. -/
theorem wires_equal {q x y z : ℕ} (hq : 1 ≤ q) (hA : x * y = q) (hB : x * z = q)
    (hC : y * z = q) : x = z ∧ y = z ∧ z ^ 2 = q := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hz : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hyz : y = z := Nat.eq_of_mul_eq_mul_left hx (hA.trans hB.symm)
  have hxy : x = y := Nat.eq_of_mul_eq_mul_right hz (hB.trans hC.symm)
  subst hyz
  exact ⟨hxy, rfl, by rw [pow_two]; exact hC⟩

/-- **The bound is never attained.** A cheapest network at rate `3/2` would have three
wires of dimension `n` with `n² = q ≥ 2`, but its slice allows only `n = 1`. -/
theorem rate_gt (K : Type) [Field K] {q : ℕ} (hq : 2 ≤ q) : 3 / 2 < rate K q := by
  refine lt_of_le_of_ne (rate_range K hq).1 fun equal => ?_
  obtain ⟨x, y, z, h, value⟩ := exists_cheapest K (q := q) (by omega)
  have exact_cost : cost x y z = 3 / 2 * Real.logb 2 q := by
    rw [← value, leastCost_eq_rate_mul K hq, ← equal]
  obtain ⟨hA, hB, hC⟩ := cuts_tight (by omega) h exact_cost
  obtain ⟨_, _, square⟩ := wires_equal (by omega) hA hB hC
  obtain ⟨a, b, c, h⟩ := h
  have one : z = 1 := by
    simpa using card_eq_one_of_square (by omega) h (by simpa using hB) (by simpa using hC)
  rw [one, one_pow] at square
  omega

end Slice

end ATG.Tensor.ManyCopies
