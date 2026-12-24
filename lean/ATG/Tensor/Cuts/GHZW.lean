import ATG.Tensor.Cuts

/-!
# GHZ and W

The optional section of chapter 3. The tensors `G` and `W` have the same singleton cut
ranks, but neither is a restriction of the other:

1. A sum of `r` simple tensors has cut rank at most `r`, so neither tensor is simple.
2. Suppose `W` is a sum of two simple tensors `a_s ⊗ M_s`. The slices `A` and `B` of `W` are
   independent combinations of `M_0` and `M_1`, so each `M_s` is a combination `xA + yB`. It
   has rank at most one, and `det (xA + yB) = -x²`, so `x = 0`. Both matrices are then
   multiples of `B`, and so is `A`, which is false.
3. Local maps cannot raise tensor rank, so `W` is not a restriction of `G`. Local maps from
   `W` to `G` would have rank two at every site, and their inverses would send `G` to `W`.

The manuscript works over `ℂ`. The proofs here hold over every field. The manuscript's
sites 1, 2, 3 are `0`, `1`, `2`.

## Sources

The argument follows the manuscript, which credits Dür, Vidal and Cirac. `tensorRank` has the
same form as the definition for three-index arrays in
`lean/OAI/LinearAlgebra/SpectralBooks/Tensor.lean` of openai/math (Apache-2.0, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`). No other upstream proof is used, and no
treatment of these two tensors was found there.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.Cuts

/-! ## Tensor rank -/

section TensorRank

variable {V : Type*} {K : Type*} [Field K]
  {H H' : V → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module K (H v)]
  [∀ v, AddCommGroup (H' v)] [∀ v, Module K (H' v)]

/-- `T` is a sum of `r` simple tensors. A factor may be zero. -/
def IsSumOfSimple (T : ⨂[K] v, H v) (r : ℕ) : Prop :=
  ∃ u : Fin r → ∀ v, H v, T = ∑ s, PiTensorProduct.tprod K (u s)

/-- The tensor rank: the least number of simple tensors whose sum is `T`. -/
noncomputable def tensorRank (T : ⨂[K] v, H v) : ℕ :=
  sInf {r | IsSumOfSimple T r}

/-- If there is at least one site, every tensor is a finite sum of simple tensors. A scalar
can be moved into one factor. -/
theorem exists_isSumOfSimple [Nonempty V] (T : ⨂[K] v, H v) : ∃ r, IsSumOfSimple T r := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨1, fun _ => Function.update x v (c • x v), ?_⟩
    rw [Fin.sum_univ_one, MultilinearMap.map_update_smul, Function.update_eq_self]
  | add T T' h h' =>
    obtain ⟨r, u, rfl⟩ := h
    obtain ⟨r', u', rfl⟩ := h'
    refine ⟨r + r', Fin.append u u', ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The least number is attained. -/
theorem isSumOfSimple_tensorRank [Nonempty V] (T : ⨂[K] v, H v) :
    IsSumOfSimple T (tensorRank T) :=
  Nat.sInf_mem (exists_isSumOfSimple T)

theorem tensorRank_le {T : ⨂[K] v, H v} {r : ℕ} (h : IsSumOfSimple T r) : tensorRank T ≤ r :=
  Nat.sInf_le h

/-- The zero tensor has tensor rank `0`. -/
theorem tensorRank_zero : tensorRank (0 : ⨂[K] v, H v) = 0 :=
  Nat.le_zero.mp (tensorRank_le ⟨Fin.elim0, by simp⟩)

/-- Local maps send a sum of `r` simple tensors to a sum of `r` simple tensors. -/
theorem IsSumOfSimple.map {T : ⨂[K] v, H v} {r : ℕ} (h : IsSumOfSimple T r)
    (A : ∀ v, H v →ₗ[K] H' v) : IsSumOfSimple (PiTensorProduct.map A T) r := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨fun s v => A v (u s v), by simp only [map_sum, PiTensorProduct.map_tprod]⟩

/-- Tensor rank cannot rise under local maps. -/
theorem tensorRank_map_le [Nonempty V] (A : ∀ v, H v →ₗ[K] H' v) (T : ⨂[K] v, H v) :
    tensorRank (PiTensorProduct.map A T) ≤ tensorRank T :=
  tensorRank_le ((isSumOfSimple_tensorRank T).map A)

variable [Fintype V] [DecidableEq V] {O : V → Type*} [∀ v, Fintype (O v)]

/-- The flattening of a simple tensor is a column times a row, so a sum of `r` simple
tensors has cut rank at most `r`. -/
theorem IsSumOfSimple.cutRank_le {T : ⨂[K] v, H v} {r : ℕ} (h : IsSumOfSimple T r)
    (S : Finset V) (b : ∀ v, Module.Basis (O v) K (H v)) :
    cutRank S (coefficients b T) ≤ r := by
  obtain ⟨u, rfl⟩ := h
  let column : Matrix (∀ v : {v // v ∈ S}, O v) (Fin r) K :=
    fun i s => ∏ v : {v // v ∈ S}, (b v).repr (u s v) (i v)
  let row : Matrix (Fin r) (∀ v : {v // v ∉ S}, O v) K :=
    fun s i => ∏ v : {v // v ∉ S}, (b v).repr (u s v) (i v)
  have factor : flattening S (coefficients b (∑ s, PiTensorProduct.tprod K (u s))) =
      column * row := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [flattening, coefficients, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Basis.piTensorProduct_repr_tprod_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    congr 1
    · refine Finset.prod_congr (by ext; simp) fun v _ => ?_
      rw [joinLabels_mem]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [joinLabels_notMem]
  rw [cutRank, factor]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using column.rank_le_card_width)

/-- A matrix of rank `r` is a product of a matrix with `r` columns and one with `r` rows.
The columns of the first are a basis of the column space. -/
theorem exists_factorization {m n : Type*} [Finite m] [Fintype n] (M : Matrix m n K) :
    ∃ (C : Matrix m (Fin M.rank) K) (R : Matrix (Fin M.rank) n K), M = C * R := by
  classical
  let c := Module.finBasis K (LinearMap.range M.mulVecLin)
  have column : ∀ j, M.col j ∈ LinearMap.range M.mulVecLin := fun j =>
    ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  refine ⟨Matrix.of fun i s => (c s : m → K) i,
    Matrix.of fun s j => c.repr ⟨_, column j⟩ s, ?_⟩
  ext i j
  have expand := congrArg (fun x : LinearMap.range M.mulVecLin => (x : m → K) i)
    (c.sum_repr ⟨_, column j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply] at expand
  rw [Matrix.mul_apply, ← expand]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section TwoSites

variable {H₂ : Fin 2 → Type*} [∀ v, AddCommGroup (H₂ v)] [∀ v, Module K (H₂ v)]
  {O₂ : Fin 2 → Type*} [∀ v, Fintype (O₂ v)]

/-- The label `i` at the first of two sites and `j` at the second. -/
def pair {L : Fin 2 → Type*} (i : L 0) (j : L 1) : ∀ v, L v
  | 0 => i
  | 1 => j

/-- The matrix of a tensor on two sites. -/
noncomputable def pairMatrix (b : ∀ v, Module.Basis (O₂ v) K (H₂ v)) (T : ⨂[K] v, H₂ v) :
    Matrix (O₂ 0) (O₂ 1) K :=
  fun i j => coefficients b T (pair i j)

/-- The flattening at the first site is this matrix, so its rank is the cut rank there. -/
theorem cutRank_eq_pairMatrix (b : ∀ v, Module.Basis (O₂ v) K (H₂ v)) (T : ⨂[K] v, H₂ v) :
    cutRank {0} (coefficients b T) = (pairMatrix b T).rank := by
  have join : ∀ r c, joinLabels (O := O₂) {0} r c = pair (r ⟨0, by decide⟩) (c ⟨1, by decide⟩) := by
    intro r c
    funext v
    match v with
    | 0 => exact joinLabels_mem (O := O₂) {0} r c ⟨0, by decide⟩
    | 1 => exact joinLabels_notMem (O := O₂) {0} r c ⟨1, by decide⟩
  apply le_antisymm
  · have same : flattening {0} (coefficients b T) = (pairMatrix b T).submatrix
        (fun r => r ⟨0, by decide⟩) (fun c => c ⟨1, by decide⟩) := by
      ext r c
      exact congrArg _ (join r c)
    rw [cutRank, same]
    exact Matrix.rank_submatrix_le _ _ _
  · let row : O₂ 0 → ∀ v : {v : Fin 2 // v ∈ ({0} : Finset (Fin 2))}, O₂ v :=
      fun i v => (Finset.mem_singleton.mp v.2).symm ▸ i
    let column : O₂ 1 → ∀ v : {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))}, O₂ v :=
      fun j v => (show v.1 = 1 by have := v.2; simp at this; omega).symm ▸ j
    have same : pairMatrix b T = (flattening {0} (coefficients b T)).submatrix row column := by
      ext i j
      exact (congrArg _ (join (row i) (column j))).symm
    rw [same]
    exact Matrix.rank_submatrix_le _ _ _

/-- **For two sites, tensor rank is matrix rank.** A factorization through `r` values writes
the tensor as a sum of `r` simple tensors, and conversely. -/
theorem tensorRank_two_sites (b : ∀ v, Module.Basis (O₂ v) K (H₂ v)) (T : ⨂[K] v, H₂ v) :
    tensorRank T = (pairMatrix b T).rank := by
  apply le_antisymm
  · obtain ⟨C, R, factor⟩ := exists_factorization (pairMatrix b T)
    refine tensorRank_le ⟨fun s => pair (∑ i, C i s • b 0 i) (∑ j, R s j • b 1 j), ?_⟩
    refine (Basis.piTensorProduct b).repr.injective (Finsupp.ext fun l => ?_)
    have vector : l = pair (l 0) (l 1) := by
      funext v
      match v with
      | 0 => rfl
      | 1 => rfl
    have entry := congrFun (congrFun factor (l 0)) (l 1)
    rw [pairMatrix, ← vector, Matrix.mul_apply] at entry
    refine entry.trans ?_
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) (congrFun ((b 0).repr_sum_self fun i => C i s) (l 0)).symm
      (congrFun ((b 1).repr_sum_self fun j => R s j) (l 1)).symm
  · rw [← cutRank_eq_pairMatrix]
    exact (isSumOfSimple_tensorRank T).cutRank_le _ _

end TwoSites

end TensorRank

/-! ## The two tensors -/

section GHZW

variable (K : Type*) [Field K]

/-- The simple tensor `e_i ⊗ e_j ⊗ e_k`, for labels `i, j, k` in `{0, 1}`. -/
noncomputable def simpleBasis (i : Fin 3 → Fin 2) : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  PiTensorProduct.tprod K fun v => Pi.single (i v) 1

/-- `G = e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁`. -/
noncomputable def ghz : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  simpleBasis K ![0, 0, 0] + simpleBasis K ![1, 1, 1]

/-- `W = e₁ ⊗ e₀ ⊗ e₀ + e₀ ⊗ e₁ ⊗ e₀ + e₀ ⊗ e₀ ⊗ e₁`. -/
noncomputable def w : ⨂[K] _ : Fin 3, (Fin 2 → K) :=
  simpleBasis K ![1, 0, 0] + simpleBasis K ![0, 1, 0] + simpleBasis K ![0, 0, 1]

/-- The coefficients in the standard bases. -/
noncomputable abbrev standardCoefficients (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) :
    (Fin 3 → Fin 2) → K :=
  coefficients (fun _ => Pi.basisFun K (Fin 2)) T

variable {K}

theorem coefficients_simpleBasis (i j : Fin 3 → Fin 2) :
    standardCoefficients K (simpleBasis K i) j = if j = i then 1 else 0 := by
  simp only [standardCoefficients, coefficients, simpleBasis,
    Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, Pi.single_apply]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem coefficients_add (T T' : ⨂[K] _ : Fin 3, (Fin 2 → K)) (j : Fin 3 → Fin 2) :
    standardCoefficients K (T + T') j =
      standardCoefficients K T j + standardCoefficients K T' j := by
  simp [standardCoefficients, coefficients]

/-- `G` is the shared label with two values. -/
theorem coefficients_ghz : standardCoefficients K (ghz K) = sharedLabel (Fin 3) K 2 := by
  funext j
  rw [ghz, coefficients_add, coefficients_simpleBasis, coefficients_simpleBasis, sharedLabel]
  have cases : ∀ j : Fin 3 → Fin 2, (j = ![0, 0, 0] ∧ j ≠ ![1, 1, 1] ∧ ∀ v u, j v = j u) ∨
      (j ≠ ![0, 0, 0] ∧ j = ![1, 1, 1] ∧ ∀ v u, j v = j u) ∨
      (j ≠ ![0, 0, 0] ∧ j ≠ ![1, 1, 1] ∧ ¬∀ v u, j v = j u) := by decide
  rcases cases j with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · rw [ite_eq_left h, ite_eq_right h', ite_eq_left h'', add_zero]
  · rw [ite_eq_right h, ite_eq_left h', ite_eq_left h'', zero_add]
  · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h'', add_zero]

/-- A coefficient of `W` is `1` when exactly one label is `1`. -/
theorem coefficients_w (j : Fin 3 → Fin 2) : standardCoefficients K (w K) j =
    (if j = ![1, 0, 0] then 1 else 0) + (if j = ![0, 1, 0] then 1 else 0) +
      if j = ![0, 0, 1] then 1 else 0 := by
  rw [w, coefficients_add, coefficients_add, coefficients_simpleBasis, coefficients_simpleBasis,
    coefficients_simpleBasis]

/-- A flattening at one site has two rows. -/
theorem cutRank_singleton_le (v : Fin 3) (T : (Fin 3 → Fin 2) → K) : cutRank {v} T ≤ 2 := by
  refine (Matrix.rank_le_card_height _).trans_eq ?_
  fin_cases v <;> rfl

/-- The two rows of a flattening of `W` are independent: one is the only row with a nonzero
entry where the other two labels are `0, 0`, and the other where they are `1, 0`. -/
theorem two_le_cutRank_w (v : Fin 3) : 2 ≤ cutRank {v} (standardCoefficients K (w K)) := by
  let rows : Fin 2 → ∀ _ : {u : Fin 3 // u ∈ ({v} : Finset (Fin 3))}, Fin 2 := fun p _ => p
  let columns : Fin 2 → ∀ _ : {u : Fin 3 // u ∉ ({v} : Finset (Fin 3))}, Fin 2 :=
    fun p u => if p = 0 ∧ u.1 = v + 1 then 1 else 0
  have identity : (flattening {v} (standardCoefficients K (w K))).submatrix rows columns = 1 := by
    ext p q
    change standardCoefficients K (w K) (joinLabels {v} (rows p) (columns q)) = _
    rw [coefficients_w, Matrix.one_apply]
    have cases : ∀ (v : Fin 3) (p q : Fin 2),
        let j : Fin 3 → Fin 2 := fun u => if u = v then p else if q = 0 ∧ u = v + 1 then 1 else 0
        (p = q ∧ ((j = ![1, 0, 0] ∧ j ≠ ![0, 1, 0] ∧ j ≠ ![0, 0, 1]) ∨
          (j ≠ ![1, 0, 0] ∧ j = ![0, 1, 0] ∧ j ≠ ![0, 0, 1]) ∨
          (j ≠ ![1, 0, 0] ∧ j ≠ ![0, 1, 0] ∧ j = ![0, 0, 1]))) ∨
        (p ≠ q ∧ j ≠ ![1, 0, 0] ∧ j ≠ ![0, 1, 0] ∧ j ≠ ![0, 0, 1]) := by decide
    have labels : joinLabels (O := fun _ => Fin 2) {v} (rows p) (columns q) =
        fun u => if u = v then p else if q = 0 ∧ u = v + 1 then 1 else 0 := by
      funext u
      by_cases h : u = v
      · rw [ite_eq_left h]
        exact joinLabels_mem (O := fun _ => Fin 2) {v} _ _ ⟨u, by simpa using h⟩
      · rw [ite_eq_right h]
        exact joinLabels_notMem (O := fun _ => Fin 2) {v} _ _ ⟨u, by simpa using h⟩
    rw [labels]
    rcases cases v p q with ⟨h, ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩⟩ | ⟨h, h₁, h₂, h₃⟩
    · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h, add_zero, add_zero]
    · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_right h₃, ite_eq_left h, zero_add, add_zero]
    · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, ite_eq_left h, zero_add, zero_add]
    · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h, add_zero, add_zero]
  have bound := Matrix.rank_submatrix_le (flattening {v} (standardCoefficients K (w K)))
    rows columns
  rwa [identity, Matrix.rank_one, Fintype.card_fin] at bound

theorem two_le_cutRank_ghz (v : Fin 3) : 2 ≤ cutRank {v} (standardCoefficients K (ghz K)) := by
  rw [coefficients_ghz]
  exact le_cutRank_sharedLabel 2 (Finset.singleton_nonempty v)
    ⟨v + 1, by fin_cases v <;> decide⟩

variable (K) in
/-- **GHZ and W.** All three singleton cut ranks of `G` and of `W` are `2`. -/
theorem ghz_w (v : Fin 3) : cutRank {v} (standardCoefficients K (ghz K)) = 2 ∧
    cutRank {v} (standardCoefficients K (w K)) = 2 :=
  ⟨le_antisymm (cutRank_singleton_le v _) (two_le_cutRank_ghz v),
    le_antisymm (cutRank_singleton_le v _) (two_le_cutRank_w v)⟩

/-! ## The tensor ranks -/

/-- The slices of `W` at the first site: `A` for `i = 0` and `B` for `i = 1`. -/
def sliceW (K : Type*) [Field K] : Fin 2 → Matrix (Fin 2) (Fin 2) K :=
  ![!![0, 1; 1, 0], !![1, 0; 0, 0]]

theorem coefficients_w_slice (i j k : Fin 2) :
    standardCoefficients K (w K) ![i, j, k] = sliceW K i j k := by
  rw [coefficients_w]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sliceW]

/-- `det (xA + yB) = -x²`. -/
theorem det_slices (x y : K) : (x • sliceW K 0 + y • sliceW K 1).det = -x ^ 2 := by
  simp [sliceW, Matrix.det_fin_two, pow_two]

/-- `W` is not a sum of two simple tensors. -/
theorem not_isSumOfSimple_w : ¬IsSumOfSimple (w K) 2 := by
  rintro ⟨u, hu⟩
  -- `W = Σ_s a_s ⊗ M_s`, where `P i s` is the coefficient of `e_i` in `a_s`.
  let P : Matrix (Fin 2) (Fin 2) K := fun i s => u s 0 i
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) K := fun s => Matrix.vecMulVec (u s 1) (u s 2)
  have slices : ∀ i, sliceW K i = ∑ s, P i s • M s := by
    intro i
    ext j k
    rw [← coefficients_w_slice, hu]
    simp [standardCoefficients, coefficients, Fin.prod_univ_three, P, M, Matrix.sum_apply,
      Matrix.vecMulVec_apply, mul_assoc]
  -- Each `M_s` has rank at most one.
  have singular : ∀ s, (M s).det = 0 := fun s => by
    simp [M, Matrix.det_fin_two, Matrix.vecMulVec_apply]
    ring
  -- `A` and `B` are independent, as two of their entries show, so `P` is invertible.
  let N : Matrix (Fin 2) (Fin 2) K := fun s i => if i = 0 then M s 0 1 else M s 0 0
  have right : P * N = 1 := by
    ext i l
    have entry : ∀ j k, ∑ s, P i s * M s j k = sliceW K i j k := fun j k => by
      rw [slices, Matrix.sum_apply]
      rfl
    rw [Matrix.mul_apply]
    fin_cases l
    · refine (entry 0 1).trans ?_
      fin_cases i <;> simp [sliceW]
    · refine (entry 0 0).trans ?_
      fin_cases i <;> simp [sliceW]
  have left : N * P = 1 := mul_eq_one_comm.mp right
  -- So each `M_s` lies in the plane spanned by `A` and `B`.
  have plane : ∀ s, M s = N s 0 • sliceW K 0 + N s 1 • sliceW K 1 := by
    intro s
    have entries : ∀ r, N s 0 * P 0 r + N s 1 * P 1 r = if s = r then 1 else 0 := fun r => by
      rw [← Matrix.one_apply, ← left, Matrix.mul_apply, Fin.sum_univ_two]
    calc M s = ∑ r, (if s = r then (1 : K) else 0) • M r := by simp
      _ = ∑ r, (N s 0 * P 0 r + N s 1 * P 1 r) • M r := by simp only [entries]
      _ = N s 0 • sliceW K 0 + N s 1 • sliceW K 1 := by
          rw [slices, slices]
          simp only [Fin.sum_univ_two, smul_add, smul_smul, add_smul]
          abel
  -- The determinant leaves only multiples of `B`.
  have multiple : ∀ s, N s 0 = 0 := fun s => by
    have := singular s
    rw [plane s, det_slices] at this
    simpa using this
  -- Then `A` is a multiple of `B` as well, but it is not.
  have entry := congrFun (congrFun right 0) 0
  simp [Matrix.mul_apply, multiple] at entry

theorem isSumOfSimple_ghz : IsSumOfSimple (ghz K) 2 :=
  ⟨![fun v => Pi.single (![0, 0, 0] v) 1, fun v => Pi.single (![1, 1, 1] v) 1], by
    simp [ghz, simpleBasis, Fin.sum_univ_two]⟩

theorem isSumOfSimple_w : IsSumOfSimple (w K) 3 :=
  ⟨![fun v => Pi.single (![1, 0, 0] v) 1, fun v => Pi.single (![0, 1, 0] v) 1,
    fun v => Pi.single (![0, 0, 1] v) 1], by
    simp [w, simpleBasis, Fin.sum_univ_three]⟩

variable (K) in
/-- **The tensor ranks of GHZ and W** are `2` and `3`. -/
theorem tensorRank_ghz_w : tensorRank (ghz K) = 2 ∧ tensorRank (w K) = 3 := by
  constructor
  · exact le_antisymm (tensorRank_le isSumOfSimple_ghz) ((two_le_cutRank_ghz 0).trans
      ((isSumOfSimple_tensorRank _).cutRank_le _ _))
  · refine le_antisymm (tensorRank_le isSumOfSimple_w) ?_
    have two_le : 2 ≤ tensorRank (w K) :=
      (two_le_cutRank_w 0).trans ((isSumOfSimple_tensorRank _).cutRank_le _ _)
    refine Nat.lt_of_le_of_ne two_le fun equal => not_isSumOfSimple_w (K := K) ?_
    have attained := isSumOfSimple_tensorRank (w K)
    rwa [← equal] at attained

/-! ## Neither tensor yields the other -/

/-- If local maps send some tensor to one with singleton cut rank `2` at `v`, then the map at
`v` has rank `2`, because its matrix is the first factor of the flattening. -/
theorem bijective_of_cutRank (A : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 2 → K))
    (T : ⨂[K] _ : Fin 3, (Fin 2 → K)) (v : Fin 3)
    (h : 2 ≤ cutRank {v} (standardCoefficients K (PiTensorProduct.map A T))) :
    Function.Bijective (A v) := by
  let b := Pi.basisFun K (Fin 2)
  let localMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) K := fun u => LinearMap.toMatrix b b (A u)
  let site : {u // u ∈ ({v} : Finset (Fin 3))} := ⟨v, Finset.mem_singleton_self v⟩
  have only : ∀ u, u = site := fun u => Subtype.ext (Finset.mem_singleton.mp u.2)
  have single : productMatrix (· ∈ ({v} : Finset (Fin 3))) localMatrix =
      (localMatrix v).submatrix (fun r => r site) (fun a => a site) := by
    ext r a
    refine Finset.prod_eq_single (s := @Finset.univ _ (Subtype.fintype _)) site
      (fun u _ hu => absurd (only u) hu) fun absent => absurd ?_ absent
    exact @Finset.mem_univ _ (Subtype.fintype _) _
  have rank_two : 2 ≤ (localMatrix v).rank := by
    refine h.trans ?_
    rw [cutRank, flattening_localMatrices {v} localMatrix _ _ (coefficients_map _ _ A T),
      Matrix.mul_assoc, single]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_submatrix_le _ _ _)
  have surjective : Function.Surjective (A v) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix] at rank_two
    simpa using rank_two
  exact ⟨LinearMap.injective_iff_surjective.mpr surjective, surjective⟩

variable (K) in
/-- **Neither state yields the other.** -/
theorem ghz_w_incomparable : ¬LocalMaps.restriction (w K) (ghz K) ∧
    ¬LocalMaps.restriction (ghz K) (w K) := by
  have not_from_ghz : ¬LocalMaps.restriction (w K) (ghz K) := by
    rintro ⟨A, h⟩
    have := tensorRank_map_le A (ghz K)
    rw [← h, (tensorRank_ghz_w K).1, (tensorRank_ghz_w K).2] at this
    omega
  refine ⟨not_from_ghz, ?_⟩
  rintro ⟨A, h⟩
  have bijective : ∀ v, Function.Bijective (A v) := fun v =>
    bijective_of_cutRank A (w K) v (h ▸ two_le_cutRank_ghz v)
  obtain ⟨B, recover⟩ := exists_inverse_maps A bijective
  exact not_from_ghz ⟨B, by rw [h, recover]⟩

end GHZW

end ATG.Tensor.Cuts
