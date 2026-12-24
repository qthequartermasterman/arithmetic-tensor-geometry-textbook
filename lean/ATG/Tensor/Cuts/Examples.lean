import ATG.Tensor.Cuts

/-!
# Examples of cuts

The four-site path of chapter 3, and the triangle of chapter 1 as a network on a graph.
The sites 1, 2, 3, 4 of the manuscript are `0`, `1`, `2`, `3` here, and the wires 12, 23
and 34 are `0`, `1` and `2`.
-/

open scoped BigOperators

namespace ATG.Tensor.Cuts

/-! ## The path with four sites -/

section Path

/-- Four sites in a row. Wire `e` joins site `e` to site `e + 1`. -/
def pathGraph : Multigraph (Fin 4) (Fin 3) where
  tail := Fin.castSucc
  head := Fin.succ
  no_loops := by decide

/-- **Different cuts of one path.** With wires of dimensions `2`, `3` and `5`, the cut
`{1, 2}` crosses only the middle wire and the cut `{1, 3}` crosses all three. -/
theorem four_site_path {K : Type*} [Field K] {O : Fin 4 → Type*} [∀ v, Fintype (O v)]
    (t : Arrays pathGraph K O (fun e => Fin (![2, 3, 5] e))) :
    cutRank {0, 1} (network pathGraph t) ≤ 3 ∧ cutRank {0, 2} (network pathGraph t) ≤ 30 := by
  constructor
  · refine (rank_le_crossing_product _ t).trans_eq ?_
    simp only [crossingProduct, Fintype.card_fin]
    decide
  · refine (rank_le_crossing_product _ t).trans_eq ?_
    simp only [crossingProduct, Fintype.card_fin]
    decide

/-- The array at the first site, with the output label giving the row. -/
def workedFirst : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]

/-- The array at the second site, as a function of `j`, `x` and `y`. -/
def workedSecond (j x y : Fin 2) : ℚ := if j = 0 then 1 else if x = y then 1 else 0

/-- The array at the third site, as a function of `k`, `y` and `z`. -/
def workedThird (k y z : Fin 2) : ℚ :=
  if k = 0 then if y = z then 1 else 0 else if y = 0 then 1 else 0

/-- The array at the fourth site, with the output label giving the row. -/
def workedFourth : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]

/-- The arrays of the worked example, each read from the wires that meet the site. -/
def workedArrays : Arrays pathGraph ℚ (fun _ => Fin 2) (fun _ => Fin 2)
  | 0, i, s => workedFirst i (s ⟨0, by decide⟩)
  | 1, j, s => workedSecond j (s ⟨0, by decide⟩) (s ⟨1, by decide⟩)
  | 2, k, s => workedThird k (s ⟨1, by decide⟩) (s ⟨2, by decide⟩)
  | 3, l, s => workedFourth l (s ⟨2, by decide⟩)

/-- The column `L_y`: sum over `x` only. -/
def workedLeft (y i j : Fin 2) : ℚ := ∑ x, workedFirst i x * workedSecond j x y

/-- The column `R_y`: sum over `z` only. -/
def workedRight (y k l : Fin 2) : ℚ := ∑ z, workedThird k y z * workedFourth l z

/-- The entries of `L_0` and `L_1`, in the order `00, 01, 10, 11`. -/
theorem worked_left_values : (workedLeft 0 0 0 = 2 ∧ workedLeft 0 0 1 = 1 ∧
      workedLeft 0 1 0 = 1 ∧ workedLeft 0 1 1 = 0) ∧
    workedLeft 1 0 0 = 2 ∧ workedLeft 1 0 1 = 1 ∧ workedLeft 1 1 0 = 1 ∧
      workedLeft 1 1 1 = 1 := by decide +kernel

/-- The entries of `R_0` and `R_1`, in the order `00, 01, 10, 11`. -/
theorem worked_right_values : (workedRight 0 0 0 = 1 ∧ workedRight 0 0 1 = 1 ∧
      workedRight 0 1 0 = 1 ∧ workedRight 0 1 1 = 2) ∧
    workedRight 1 0 0 = 0 ∧ workedRight 1 0 1 = 1 ∧ workedRight 1 1 0 = 0 ∧
      workedRight 1 1 1 = 0 := by decide +kernel

/-- The full contraction also sums over the value `y` of the crossing wire. -/
theorem worked_contraction : ∀ i : Fin 4 → Fin 2, network pathGraph workedArrays i =
    ∑ y, workedLeft y (i 0) (i 1) * workedRight y (i 2) (i 3) := by decide +kernel

/-- The matrix `M` displayed in the text. The row of `(i, j)` has number `2i + j`, and the
column of `(k, l)` has number `2k + l`. -/
theorem worked_matrix : ∀ i j k l : Fin 2, network pathGraph workedArrays ![i, j, k, l] =
    !![2, 4, 2, 4; 1, 2, 1, 2; 1, 2, 1, 2; 0, 1, 0, 0]
      (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) := by decide +kernel

/-- The matrix with columns `L_0` and `L_1`. -/
def workedColumns : Matrix (∀ _ : {v : Fin 4 // v ∈ ({0, 1} : Finset (Fin 4))}, Fin 2)
    (Fin 2) ℚ :=
  fun r y => workedLeft y (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)

/-- The matrix with columns `R_0` and `R_1`. -/
def workedRows : Matrix (∀ _ : {v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4))}, Fin 2)
    (Fin 2) ℚ :=
  fun c y => workedRight y (c ⟨2, by decide⟩) (c ⟨3, by decide⟩)

/-- `M = L_0 R_0ᵀ + L_1 R_1ᵀ`, written as one matrix product. -/
theorem worked_factorization : flattening {0, 1} (network pathGraph workedArrays) =
    workedColumns * workedRows.transpose := by
  ext r c
  exact worked_contraction _

/-- **A cut through a path.** The two values of the crossing wire give rank at most `2`. The
first and last rows are independent, as their first two columns show. -/
theorem worked_path : cutRank {0, 1} (network pathGraph workedArrays) = 2 := by
  apply le_antisymm
  · rw [cutRank, worked_factorization]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · let rows : Fin 2 → ∀ v : {v : Fin 4 // v ∈ ({0, 1} : Finset (Fin 4))}, Fin 2 := fun p _ => p
    let columns : Fin 2 → ∀ v : {v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4))}, Fin 2 :=
      fun p v => if v.1 = 3 then p else 0
    have corner : (flattening {0, 1} (network pathGraph workedArrays)).submatrix rows columns =
        !![2, 4; 0, 1] := by
      ext p q
      fin_cases p <;> fin_cases q <;> decide +kernel
    have independent : (!![2, 4; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (by simp)),
        Fintype.card_fin]
    calc 2 = _ := independent.symm
      _ ≤ _ := corner ▸ Matrix.rank_submatrix_le _ rows columns

end Path

/-! ## The triangle of chapter 1 -/

section Triangle

open ATG.Tensor.ExactNetwork (contract)

/-- Sites `A`, `B`, `C` are `0`, `1`, `2`, and wires `AB`, `AC`, `BC` are `0`, `1`, `2`. -/
def triangleGraph : Multigraph (Fin 3) (Fin 3) where
  tail := ![0, 0, 1]
  head := ![1, 2, 2]
  no_loops := by decide

variable {K : Type} [Field K] {O X : Fin 3 → Type}

/-- The three site matrices of chapter 1 as arrays of a network. -/
def triangleArrays (a : Matrix (O 0) (X 0 × X 1) K) (b : Matrix (O 1) (X 0 × X 2) K)
    (c : Matrix (O 2) (X 1 × X 2) K) : Arrays triangleGraph K O X
  | 0, i, s => a i (s ⟨0, by decide⟩, s ⟨1, by decide⟩)
  | 1, j, s => b j (s ⟨0, by decide⟩, s ⟨2, by decide⟩)
  | 2, k, s => c k (s ⟨1, by decide⟩, s ⟨2, by decide⟩)

/-- For a triangle, the contraction is the one defined in chapter 1. -/
theorem network_triangle [∀ e, Fintype (X e)] (a : Matrix (O 0) (X 0 × X 1) K)
    (b : Matrix (O 1) (X 0 × X 2) K) (c : Matrix (O 2) (X 1 × X 2) K) (i : ∀ v, O v) :
    network triangleGraph (triangleArrays a b c) i = contract a b c (i 0) (i 1) (i 2) := by
  let values : (∀ e, X e) ≃ X 0 × X 1 × X 2 :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p e => match e with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2
      left_inv := fun x => by funext e; fin_cases e <;> rfl
      right_inv := fun _ => rfl }
  unfold network contract
  rw [← Equiv.sum_comp values.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  exact Fin.prod_univ_three _

/-- With three sites, the shared label is the one defined in chapter 1. -/
theorem sharedLabel_triangle (q : ℕ) (i : Fin 3 → Fin q) :
    sharedLabel (Fin 3) K q i = ATG.Tensor.ExactNetwork.sharedLabel q (i 0) (i 1) (i 2) := by
  have equal : (∀ v w, i v = i w) ↔ i 0 = i 1 ∧ i 1 = i 2 := by
    refine ⟨fun h => ⟨h 0 1, h 1 2⟩, ?_⟩
    rintro ⟨h, h'⟩ v w
    fin_cases v <;> fin_cases w <;> simp_all
  simp only [sharedLabel, ATG.Tensor.ExactNetwork.sharedLabel, equal]

end Triangle

end ATG.Tensor.Cuts
