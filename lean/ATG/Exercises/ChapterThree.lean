import ATG.Tensor.Cuts.Examples

/-!
# Exercise solutions for chapter 3

Checked solutions for the exercises on cuts through a network. Each theorem that states an
exercise has the checked solution as its proof, which follows the written solution. No
exercise requires a reader to use Lean. As in `ATG.Tensor.Cuts.Examples`, the sites
1, 2, 3, 4 of the manuscript are `0`, `1`, `2`, `3`.
-/

open scoped BigOperators

namespace ATG.Exercises.ChapterThree

open ATG.Tensor.Cuts

/-! ## Two facts about matrix rank -/

section Rank

variable {K : Type*} [Field K]

/-- A square submatrix with nonzero determinant bounds the rank from below. -/
theorem le_rank_of_det_ne_zero {m n : Type*} [Fintype n] {d : ℕ} (M : Matrix m n K)
    (rows : Fin d → m) (columns : Fin d → n) (h : (M.submatrix rows columns).det ≠ 0) :
    d ≤ M.rank := by
  have full := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [Fintype.card_fin] at full
  exact full.symm.trans_le (Matrix.rank_submatrix_le M rows columns)

/-- The column space of a sum lies in the sum of the column spaces. -/
theorem rank_add_le {m n : Type*} [Finite m] [Fintype n] (M N : Matrix m n K) :
    (M + N).rank ≤ M.rank + N.rank := by
  have columns : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.range_add_le _ _
  exact (Submodule.finrank_mono columns).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

end Rank

/-! ## Direct use of the cut bound -/

section Direct

/-- The crossing products of the path with wires of dimensions `2`, `3` and `5`. -/
theorem exercise1 :
    let D := crossingProduct pathGraph (fun e => Fin (![2, 3, 5] e))
    (D {0} = 2 ∧ D {1} = 6 ∧ D {2} = 15 ∧ D {3} = 5 ∧ D {0, 1} = 3 ∧ D {0, 2} = 30 ∧
      D {0, 3} = 10) ∧
      ∀ S : Finset (Fin 4), S ≠ ∅ → S ≠ Finset.univ → 2 ≤ D S ∧ D S ≤ 30 := by
  simp only [crossingProduct, Fintype.card_fin]
  decide +kernel

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {K : Type*} [Field K] {O : V → Type*} [∀ v, Fintype (O v)]
  {X : E → Type*} [∀ e, Fintype (X e)]

/-- If no wire crosses, the cut rank is at most `1`. There is only one choice of crossing
values, so the tensor is a product. -/
theorem exercise4 (S : Finset V) (none : ∀ e, ¬G.Crosses S e) (t : Arrays G K O X) :
    cutRank S (network G t) ≤ 1 ∧
      ∃ (L : (∀ v : {v // v ∈ S}, O v) → K) (R : (∀ v : {v // v ∉ S}, O v) → K),
        ∀ r c, network G t (joinLabels S r c) = L r * R c := by
  constructor
  · refine (rank_le_crossing_product S t).trans_eq ?_
    rw [crossingProduct, Finset.filter_false_of_mem fun e _ => none e, Finset.prod_empty]
  · let a : CrossingValues G S X := fun e => absurd e.2 (none e)
    have only : ∀ b : CrossingValues G S X, b = a := fun b => funext fun e => absurd e.2 (none e)
    refine ⟨fun r => leftFactor S t r a, fun c => rightFactor S t c a, fun r c => ?_⟩
    change flattening S (network G t) r c = _
    rw [flattening_network, Matrix.mul_apply]
    exact Fintype.sum_eq_single a fun b hb => absurd (only b) hb

omit [DecidableEq E] in
/-- A cut and its complement have the same crossing wires, and their flattenings are
transposes of each other. -/
theorem exercise8 (S : Finset V) (T : (∀ v, O v) → K) :
    crossingProduct G X S = crossingProduct G X Sᶜ ∧ cutRank S T = cutRank Sᶜ T := by
  constructor
  · refine Finset.prod_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
    simp only [Multigraph.Crosses, Finset.mem_compl, not_iff_not]
  · let rows : (∀ v : {v // v ∈ Sᶜ}, O v) ≃ (∀ v : {v // v ∉ S}, O v) :=
      { toFun := fun r v => r ⟨v, Finset.mem_compl.mpr v.2⟩
        invFun := fun r v => r ⟨v, Finset.mem_compl.mp v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let columns : (∀ v : {v // v ∉ Sᶜ}, O v) ≃ (∀ v : {v // v ∈ S}, O v) :=
      { toFun := fun c v => c ⟨v, fun h => Finset.mem_compl.mp h v.2⟩
        invFun := fun c v => c ⟨v, by simpa using v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have transposed : flattening Sᶜ T = (flattening S T).transpose.submatrix rows columns := by
      ext r c
      change T _ = T _
      congr 1
      funext v
      by_cases hv : v ∈ S
      · exact (joinLabels_notMem Sᶜ r c ⟨v, by simpa using hv⟩).trans
          (joinLabels_mem S (columns c) (rows r) ⟨v, hv⟩).symm
      · exact (joinLabels_mem Sᶜ r c ⟨v, by simpa using hv⟩).trans
          (joinLabels_notMem S (columns c) (rows r) ⟨v, hv⟩).symm
    rw [cutRank, cutRank, transposed, Matrix.rank_submatrix, Matrix.rank_transpose]

end Direct

/-! ## Calculations with the worked example -/

section Worked

/-- The flattening of the worked example at `{1, 3}`. The first two rows are equal, and three
rows are independent, so the rank is `3`. The crossing product is `8`, but a matrix with four
rows has rank at most `4`. -/
theorem other_cut :
    (∀ i j k l : Fin 2, network pathGraph workedArrays ![i, j, k, l] =
      !![2, 4, 1, 2; 2, 4, 1, 2; 1, 2, 0, 1; 1, 2, 0, 0]
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))) ∧
      cutRank {0, 2} (network pathGraph workedArrays) = 3 ∧
      crossingProduct pathGraph (fun _ => Fin 2) {0, 2} = 8 ∧
      ∀ T : (Fin 4 → Fin 2) → ℚ, cutRank {0, 2} T ≤ 4 := by
  refine ⟨by decide +kernel, ?_, ?_, fun T => ?_⟩
  · let M := flattening {0, 2} (network pathGraph workedArrays)
    -- The rows `00`, `10` and `11`. Row `01` is equal to row `00`.
    let rows : Fin 3 → ∀ v : {v : Fin 4 // v ∈ ({0, 2} : Finset (Fin 4))}, Fin 2 :=
      fun p v => if v.1 = 0 then ![0, 1, 1] p else ![0, 0, 1] p
    let number : (∀ v : {v : Fin 4 // v ∈ ({0, 2} : Finset (Fin 4))}, Fin 2) → Fin 3 :=
      fun r => if r ⟨0, by decide⟩ = 0 then 0 else if r ⟨2, by decide⟩ = 0 then 1 else 2
    let columns : Fin 3 → ∀ v : {v : Fin 4 // v ∉ ({0, 2} : Finset (Fin 4))}, Fin 2 :=
      fun p v => if v.1 = 1 then ![0, 1, 1] p else ![0, 0, 1] p
    apply le_antisymm
    · have repeated : M = (M.submatrix rows id).submatrix number id := by
        have equal : ∀ r c, M r c = M (rows (number r)) c := by
          have entry : ∀ r c, M r c = network pathGraph workedArrays
              ![r ⟨0, by decide⟩, c ⟨1, by decide⟩, r ⟨2, by decide⟩, c ⟨3, by decide⟩] := by
            intro r c
            change network pathGraph workedArrays _ = _
            congr 1
            funext v
            fin_cases v <;> rfl
          intro r c
          rw [entry, entry]
          have cases : ∀ i k j l : Fin 2,
              let p : Fin 3 := if i = 0 then 0 else if k = 0 then 1 else 2
              network pathGraph workedArrays ![i, j, k, l] =
                network pathGraph workedArrays ![![0, 1, 1] p, j, ![0, 0, 1] p, l] := by
            decide +kernel
          exact cases _ _ _ _
        ext r c
        exact equal r c
      calc M.rank = _ := congrArg Matrix.rank repeated
        _ ≤ (M.submatrix rows id).rank := Matrix.rank_submatrix_le _ _ _
        _ ≤ 3 := by simpa using (M.submatrix rows id).rank_le_card_height
    · refine le_rank_of_det_ne_zero M rows columns ?_
      have corner : M.submatrix rows columns = !![2, 1, 2; 1, 0, 1; 1, 0, 0] := by
        ext p q
        fin_cases p <;> fin_cases q <;> decide +kernel
      rw [corner]
      norm_num [Matrix.det_fin_three]
  · simp only [crossingProduct, Fintype.card_fin]
    decide +kernel
  · exact (Matrix.rank_le_card_height _).trans_eq (by decide +kernel)

/-- The worked example with the identity matrix at site 4. -/
def changedArrays : Arrays pathGraph ℚ (fun _ => Fin 2) (fun _ => Fin 2)
  | 0, i, s => workedArrays 0 i s
  | 1, j, s => workedArrays 1 j s
  | 2, k, s => workedArrays 2 k s
  | 3, l, s => (1 : Matrix (Fin 2) (Fin 2) ℚ) l (s ⟨2, by decide⟩)

/-- The new column `R_y`. -/
def changedRight (y k l : Fin 2) : ℚ :=
  ∑ z, workedThird k y z * (1 : Matrix (Fin 2) (Fin 2) ℚ) l z

/-- Only the right of the cut changes. The columns `L_0` and `L_1` are those of the worked
example, `R_0` is new and `R_1` stays the same. The rank is still `2`. -/
theorem change_one_side :
    (∀ i : Fin 4 → Fin 2, network pathGraph changedArrays i =
      ∑ y, workedLeft y (i 0) (i 1) * changedRight y (i 2) (i 3)) ∧
    (changedRight 0 0 0 = 1 ∧ changedRight 0 0 1 = 0 ∧ changedRight 0 1 0 = 1 ∧
      changedRight 0 1 1 = 1) ∧
    (∃ k l, changedRight 0 k l ≠ workedRight 0 k l) ∧
    (∀ k l, changedRight 1 k l = workedRight 1 k l) ∧
    (∀ i j k l : Fin 2, network pathGraph changedArrays ![i, j, k, l] =
      !![2, 2, 2, 2; 1, 1, 1, 1; 1, 1, 1, 1; 0, 1, 0, 0]
        (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))) ∧
    cutRank {0, 1} (network pathGraph changedArrays) = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, le_antisymm ?_ ?_⟩
  · refine (rank_le_crossing_product _ _).trans_eq ?_
    simp only [crossingProduct, Fintype.card_fin]
    decide +kernel
  · let rows : Fin 2 → ∀ v : {v : Fin 4 // v ∈ ({0, 1} : Finset (Fin 4))}, Fin 2 := fun p _ => p
    let columns : Fin 2 → ∀ v : {v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4))}, Fin 2 :=
      fun p v => if v.1 = 3 then p else 0
    refine le_rank_of_det_ne_zero _ rows columns ?_
    have corner : (flattening {0, 1} (network pathGraph changedArrays)).submatrix rows columns =
        !![2, 2; 0, 1] := by
      ext p q
      fin_cases p <;> fin_cases q <;> decide +kernel
    rw [corner]
    norm_num

end Worked

/-! ## Ruling out networks and restrictions -/

section RuleOut

/-- Four sites in a circle, with wires 12, 23, 34 and 41. -/
def circleGraph : Multigraph (Fin 4) (Fin 4) where
  tail := fun e => e
  head := fun e => e + 1
  no_loops := by decide

/-- Every singleton cut has crossing product `6`, but the cut `{2, 3}` has only `4`. -/
theorem rule_out_cycle (K : Type*) [Field K] :
    (∀ v, 5 ≤ crossingProduct circleGraph (fun e => Fin (![2, 3, 2, 3] e)) {v}) ∧
      ¬∃ t : Arrays circleGraph K (fun _ => Fin 5) (fun e => Fin (![2, 3, 2, 3] e)),
        network circleGraph t = sharedLabel (Fin 4) K 5 := by
  constructor
  · simp only [crossingProduct, Fintype.card_fin]
    decide +kernel
  · rintro ⟨t, h⟩
    have bound := sharedLabel_le_crossing_product t h (S := {1, 2}) (by decide) (by decide)
    simp only [crossingProduct, Fintype.card_fin] at bound
    revert bound
    decide +kernel

/-- Two sites joined by one wire. -/
def pairGraph : Multigraph (Fin 2) (Fin 1) where
  tail := fun _ => 0
  head := fun _ => 1
  no_loops := by decide

/-- Two sites, one wire of dimension `2`, and every array entry equal to `1`. The contraction is
nonzero of cut rank `1`, although `D_S = 2`: the two terms are equal. If every entry is `0`
instead, both terms are zero and the cut rank is `0`. -/
theorem rank_equals_error :
    let ones : Arrays pairGraph ℚ (fun _ => Fin 2) (fun _ => Fin 2) := fun _ _ _ => 1
    let zeros : Arrays pairGraph ℚ (fun _ => Fin 2) (fun _ => Fin 2) := fun _ _ _ => 0
    crossingProduct pairGraph (fun _ => Fin 2) {0} = 2 ∧ (∀ i, network pairGraph ones i = 2) ∧
      cutRank {0} (network pairGraph ones) = 1 ∧ cutRank {0} (network pairGraph zeros) = 0 := by
  intro ones zeros
  have entries : ∀ i, network pairGraph ones i = 2 := by decide +kernel
  refine ⟨?_, entries, le_antisymm ?_ ?_, ?_⟩
  · simp only [crossingProduct, Fintype.card_fin]
    decide
  · have product : flattening {0} (network pairGraph ones) =
        Matrix.vecMulVec (fun _ => 2) (fun _ => 1) := by
      ext r c
      rw [Matrix.vecMulVec_apply, mul_one]
      exact entries _
    rw [cutRank, product]
    exact Matrix.rank_vecMulVec_le _ _
  · refine le_rank_of_det_ne_zero _ (fun _ _ => 0) (fun _ _ => 0) ?_
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    exact (entries _).trans_ne two_ne_zero
  · have zero : flattening {0} (network pairGraph zeros) = 0 := by
      ext r c
      change network pairGraph zeros _ = 0
      simp [network, zeros]
    rw [cutRank, zero, Matrix.rank_zero]

/-- `Δ₄(3)` is not a restriction of the tensor in the worked example, by the cut `{1, 2}`. The
singleton cuts also show this, for every tensor with two output labels at each site. -/
theorem restriction_target (A : Fin 4 → (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
    (T : PiTensorProduct ℚ fun _ : Fin 4 => (Fin 2 → ℚ)) :
    (coefficients (fun _ => Pi.basisFun ℚ (Fin 2)) T = network pathGraph workedArrays →
      coefficients (fun _ => Pi.basisFun ℚ (Fin 3)) (PiTensorProduct.map A T) ≠
        sharedLabel (Fin 4) ℚ 3) ∧
    (∀ v, cutRank {v} (coefficients (fun _ => Pi.basisFun ℚ (Fin 2)) T) ≤ 2 ∧
      3 ≤ cutRank {v} (sharedLabel (Fin 4) ℚ 3)) ∧
    coefficients (fun _ => Pi.basisFun ℚ (Fin 3)) (PiTensorProduct.map A T) ≠
      sharedLabel (Fin 4) ℚ 3 := by
  have no_rise := fun S => rank_map_le S (fun _ => Pi.basisFun ℚ (Fin 2))
    (fun _ => Pi.basisFun ℚ (Fin 3)) A T
  have singleton : ∀ v, cutRank {v} (coefficients (fun _ => Pi.basisFun ℚ (Fin 2)) T) ≤ 2 ∧
      3 ≤ cutRank {v} (sharedLabel (Fin 4) ℚ 3) := fun v => by
    constructor
    · exact (Matrix.rank_le_card_height _).trans_eq (by revert v; decide +kernel)
    · exact le_cutRank_sharedLabel 3 (Finset.singleton_nonempty v) (by revert v; decide)
  refine ⟨fun h equal => ?_, singleton, fun equal => ?_⟩
  · have bound := no_rise {0, 1}
    rw [equal, h, worked_path] at bound
    have := (le_cutRank_sharedLabel (K := ℚ) 3 (S := ({0, 1} : Finset (Fin 4)))
      (by decide) (by decide)).trans bound
    omega
  · have bound := no_rise {0}
    rw [equal] at bound
    have := ((singleton 0).2.trans bound).trans (singleton 0).1
    omega

end RuleOut

/-! ## Sums of networks -/

section Sums

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

/-- The rank of a sum is at most the sum of the ranks. -/
theorem cutRank_sum_le {O : V → Type*} [∀ v, Fintype (O v)] (S : Finset V) {m D : ℕ}
    (T : Fin m → (∀ v, O v) → K) (h : ∀ j, cutRank S (T j) ≤ D) :
    cutRank S (∑ j, T j) ≤ m * D := by
  have split : flattening S (∑ j, T j) = ∑ j, flattening S (T j) := by
    ext r c
    rw [Matrix.sum_apply]
    exact Finset.sum_apply _ _ _
  have subadditive : ∀ J : Finset (Fin m),
      (∑ j ∈ J, flattening S (T j)).rank ≤ J.card * D := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J absent ih =>
      rw [Finset.sum_insert absent, Finset.card_insert_of_notMem absent, add_mul, one_mul,
        add_comm (J.card * D)]
      exact (rank_add_le _ _).trans (add_le_add (h j) ih)
  rw [cutRank, split]
  simpa using subadditive Finset.univ

/-- A sum of `m` networks, on any graphs, has cut rank at most `mD`. For the shared label on the
four-site path, the cut `{1, 2}` gives `q ≤ md`. -/
theorem exercise9 {m : ℕ} :
    (∀ {O : V → Type*} [∀ v, Fintype (O v)] {E : Fin m → Type*} [∀ j, Fintype (E j)]
      [∀ j, DecidableEq (E j)] (G : ∀ j, Multigraph V (E j)) {X : ∀ j, E j → Type*}
      [∀ j e, Fintype (X j e)] (t : ∀ j, Arrays (G j) K O (X j)) (S : Finset V) (D : ℕ),
      (∀ j, crossingProduct (G j) (X j) S ≤ D) → cutRank S (∑ j, network (G j) (t j)) ≤ m * D) ∧
    ∀ (q d : ℕ) (t : Fin m → Arrays pathGraph K (fun _ => Fin q) (fun _ => Fin d)),
      ∑ j, network pathGraph (t j) = sharedLabel (Fin 4) K q → q ≤ m * d := by
  constructor
  · intro O _ E _ _ G X _ t S D h
    exact cutRank_sum_le S _ fun j => (rank_le_crossing_product S (t j)).trans (h j)
  · intro q d t h
    have crossing : crossingProduct pathGraph (fun _ => Fin d) {0, 1} = d := by
      have middle : (Finset.univ.filter (pathGraph.Crosses {0, 1})) = {1} := by decide
      rw [crossingProduct, middle, Finset.prod_singleton, Fintype.card_fin]
    have upper := cutRank_sum_le {0, 1} (fun j => network pathGraph (t j)) fun j =>
      (rank_le_crossing_product _ (t j)).trans_eq crossing
    rw [h] at upper
    exact (le_cutRank_sharedLabel q (by decide) (by decide)).trans upper

end Sums

/-! ## Uncrossing two cuts -/

section Uncrossing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)
  (X : E → Type*) [∀ e, Fintype (X e)] [∀ e, Nonempty (X e)]

omit [Fintype V] in
theorem crossingProduct_pos (S : Finset V) : 0 < crossingProduct G X S :=
  Finset.prod_pos fun _ _ => Fintype.card_pos

omit [Fintype V] in
/-- Compare how often each wire is counted on the two sides. -/
theorem crossingProduct_inter_mul_union_le (S U : Finset V) :
    crossingProduct G X (S ∩ U) * crossingProduct G X (S ∪ U) ≤
      crossingProduct G X S * crossingProduct G X U := by
  simp only [crossingProduct, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun e _ => ?_
  have one_le : 1 ≤ Fintype.card (X e) := Fintype.card_pos
  have square : 1 ≤ Fintype.card (X e) * Fintype.card (X e) := Nat.mul_le_mul one_le one_le
  by_cases h₁ : G.tail e ∈ S <;> by_cases h₂ : G.tail e ∈ U <;>
    by_cases h₃ : G.head e ∈ S <;> by_cases h₄ : G.head e ∈ U <;>
    simp [Multigraph.Crosses, h₁, h₂, h₃, h₄, square]

omit [Fintype V] in
/-- If `S` and `U` are smallest among the cuts that contain `s` but not `t`, then so are their
intersection and their union. -/
theorem uncrossing (S U : Finset V) :
    crossingProduct G X (S ∩ U) * crossingProduct G X (S ∪ U) ≤
      crossingProduct G X S * crossingProduct G X U ∧
    ∀ (s t : V) (m : ℕ), (∀ C : Finset V, s ∈ C → t ∉ C → m ≤ crossingProduct G X C) →
      s ∈ S → t ∉ S → s ∈ U → t ∉ U → crossingProduct G X S = m → crossingProduct G X U = m →
      crossingProduct G X (S ∩ U) = m ∧ crossingProduct G X (S ∪ U) = m := by
  refine ⟨crossingProduct_inter_mul_union_le G X S U, ?_⟩
  intro s t m least hsS htS hsU htU hS hU
  have product := crossingProduct_inter_mul_union_le G X S U
  have inter := least (S ∩ U) (Finset.mem_inter.mpr ⟨hsS, hsU⟩)
    fun h => htS (Finset.mem_inter.mp h).1
  have union := least (S ∪ U) (Finset.mem_union_left _ hsS)
    fun h => (Finset.mem_union.mp h).elim htS htU
  have positive : 0 < m := hS ▸ crossingProduct_pos G X S
  rw [hS, hU] at product
  constructor <;> nlinarith

end Uncrossing

end ATG.Exercises.ChapterThree
