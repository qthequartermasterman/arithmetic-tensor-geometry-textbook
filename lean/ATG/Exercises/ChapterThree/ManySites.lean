import ATG.Exercises.ChapterThree
import ATG.Tensor.Cuts.GHZW

/-!
# Exercise solutions for chapter 3: W on many sites

`W_n` has cut rank `2` at every cut, but its tensor rank is `n`. The solutions follow the
written ones and hold over every field.
-/

open scoped BigOperators TensorProduct

namespace ATG.Exercises.ChapterThree

open ATG.Tensor.Cuts

variable (K : Type*) [Field K]

section Definitions

variable (V : Type*)

/-- The simple tensor with `e₀` at every site. -/
noncomputable def zeros : ⨂[K] _ : V, (Fin 2 → K) := PiTensorProduct.tprod K fun _ => Pi.single 0 1

variable [Fintype V] [DecidableEq V]

/-- The sum of the simple tensors with `e₁` at one site and `e₀` at all the others. -/
noncomputable def manyW : ⨂[K] _ : V, (Fin 2 → K) :=
  ∑ v, PiTensorProduct.tprod K (Function.update (fun _ => Pi.single 0 1) v (Pi.single 1 1))

end Definitions

/-! ## The cut ranks -/

section Cuts

variable {K} {V : Type*} [Fintype V] [DecidableEq V]

/-- The product of the coordinates picks out the labels `1` at `v` and `0` elsewhere. -/
theorem coefficients_manyW (j : V → Fin 2) :
    coefficients (fun _ => Pi.basisFun K (Fin 2)) (manyW K V) j =
      ∑ v, if j = Pi.single v 1 then 1 else 0 := by
  simp only [coefficients, manyW, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]
  refine Finset.sum_congr rfl fun v _ => ?_
  have entry : ∀ u, (Function.update (fun _ => Pi.single 0 1) v (Pi.single 1 1) :
      V → Fin 2 → K) u (j u) = if j u = (Pi.single v 1 : V → Fin 2) u then 1 else 0 := fun u => by
    by_cases h : u = v
    · subst h; simp [Pi.single_apply]
    · simp [h, Pi.single_apply]
  simp only [entry]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

/-- `1` if exactly one label is `1`, and `0` otherwise, for the labels on one side. -/
noncomputable def oneOne {U : Type*} [Fintype U] [DecidableEq U] (r : U → Fin 2) : K :=
  ∑ v, if r = Pi.single v 1 then 1 else 0

/-- `1` if all labels are `0`, and `0` otherwise. -/
noncomputable def allZero {U : Type*} [Fintype U] (r : U → Fin 2) : K := if r = 0 then 1 else 0

omit [Fintype V] in
/-- Labels on both sides together have their only `1` at `v` in `S` when those in `S` do and
the others are all `0`. -/
theorem join_eq_single (S : Finset V) (r : {v // v ∈ S} → Fin 2) (c : {v // v ∉ S} → Fin 2) :
    (∀ v : {v // v ∈ S}, joinLabels (O := fun _ => Fin 2) S r c = Pi.single v.1 1 ↔
      r = Pi.single v 1 ∧ c = 0) ∧
    ∀ v : {v // v ∉ S}, joinLabels (O := fun _ => Fin 2) S r c = Pi.single v.1 1 ↔
      r = 0 ∧ c = Pi.single v 1 := by
  have split : ∀ j : V → Fin 2, joinLabels (O := fun _ => Fin 2) S r c = j ↔
      (r = fun v : {v // v ∈ S} => j v.1) ∧ c = fun v : {v // v ∉ S} => j v.1 := by
    intro j
    constructor
    · rintro rfl
      exact ⟨funext fun v => (joinLabels_mem (O := fun _ => Fin 2) S r c v).symm,
        funext fun v => (joinLabels_notMem (O := fun _ => Fin 2) S r c v).symm⟩
    · rintro ⟨hr, hc⟩
      funext v
      by_cases h : v ∈ S
      · exact (joinLabels_mem (O := fun _ => Fin 2) S r c ⟨v, h⟩).trans (congrFun hr ⟨v, h⟩)
      · exact (joinLabels_notMem (O := fun _ => Fin 2) S r c ⟨v, h⟩).trans (congrFun hc ⟨v, h⟩)
  constructor
  · intro v
    rw [split]
    refine and_congr (Eq.congr_right ?_) (Eq.congr_right ?_)
    · funext u
      by_cases h : u = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e : u.1 = v.1 => h (Subtype.ext e)]
    · funext u
      exact Pi.single_eq_of_ne (fun h : u.1 = v.1 => u.2 (h ▸ v.2)) _
  · intro v
    rw [split]
    refine and_congr (Eq.congr_right ?_) (Eq.congr_right ?_)
    · funext u
      exact Pi.single_eq_of_ne (fun h : u.1 = v.1 => v.2 (h ▸ u.2)) _
    · funext u
      by_cases h : u = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e : u.1 = v.1 => h (Subtype.ext e)]

/-- The two kinds of nonzero rows: exactly one label `1` in `S`, or none. -/
theorem flattening_manyW (S : Finset V) (r : {v // v ∈ S} → Fin 2) (c : {v // v ∉ S} → Fin 2) :
    flattening S (coefficients (fun _ => Pi.basisFun K (Fin 2)) (manyW K V)) r c =
      oneOne r * allZero c + allZero r * oneOne c := by
  rw [flattening, coefficients_manyW, ← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
  rw [oneOne, oneOne, allZero, allZero, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr (by ext; simp) fun v _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
    exact if_congr ((join_eq_single S r c).1 v) rfl rfl
  · refine Finset.sum_congr (by ext; simp) fun v _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
    exact if_congr ((join_eq_single S r c).2 v) rfl rfl

theorem oneOne_single {U : Type*} [Fintype U] [DecidableEq U] (v : U) :
    oneOne (K := K) (Pi.single v 1) = 1 := by
  rw [oneOne, Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    refine ite_eq_right fun h => ?_
    have := congrFun h v
    simp [Ne.symm hu] at this
  · simp

theorem oneOne_zero {U : Type*} [Fintype U] [DecidableEq U] :
    oneOne (K := K) (0 : U → Fin 2) = 0 :=
  Finset.sum_eq_zero fun v _ => ite_eq_right fun h => by simpa using (congrFun h v).symm

theorem allZero_single {U : Type*} [Fintype U] [DecidableEq U] (v : U) :
    allZero (K := K) (Pi.single v 1) = 0 :=
  ite_eq_right fun h => by simpa using congrFun h v

variable (K) in
/-- `W_n` has cut rank `2` at every `S` that is neither empty nor everything. There are only
two different nonzero rows, and they are nonzero in different columns. -/
theorem many_site_w_cuts (S : Finset V) (inside : S.Nonempty) (outside : ∃ v, v ∉ S) :
    cutRank S (coefficients (fun _ => Pi.basisFun K (Fin 2)) (manyW K V)) = 2 := by
  apply le_antisymm
  · have rows : flattening S (coefficients (fun _ => Pi.basisFun K (Fin 2)) (manyW K V)) =
        Matrix.vecMulVec oneOne allZero + Matrix.vecMulVec allZero oneOne := by
      ext r c
      exact flattening_manyW S r c
    rw [cutRank, rows]
    exact (rank_add_le _ _).trans
      (add_le_add (Matrix.rank_vecMulVec_le _ _) (Matrix.rank_vecMulVec_le _ _))
  · obtain ⟨s, hs⟩ := inside
    obtain ⟨t, ht⟩ := outside
    refine le_rank_of_det_ne_zero _ ![0, Pi.single ⟨s, hs⟩ 1] ![Pi.single ⟨t, ht⟩ 1, 0] ?_
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply, flattening_manyW, Matrix.cons_val_zero,
      Matrix.cons_val_one, oneOne_single, oneOne_zero, allZero_single]
    simp [allZero]

end Cuts

/-! ## The tensor rank -/

section TensorRank

variable {K} {V : Type*} [Fintype V] [DecidableEq V]

/-- The map that fixes `e₀` and sends `e₁` to `e₁ + c e₀`, at the site `v`. -/
noncomputable def shift (v : V) (c : K) : V → (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  Function.update (fun _ => LinearMap.id) v
    (LinearMap.id + (LinearMap.proj 1).smulRight (Pi.single 0 c))

omit [Fintype V] in
theorem map_shift_zeros (v : V) (c : K) :
    PiTensorProduct.map (shift v c) (zeros K V) = zeros K V := by
  rw [zeros, PiTensorProduct.map_tprod]
  congr 1
  funext u
  by_cases h : u = v
  · subst h; simp [shift]
  · simp [shift, h]

/-- Only the term with `e₁` at `v` changes, and it gains `c` times `zeros`. -/
theorem map_shift_manyW (v : V) (c : K) :
    PiTensorProduct.map (shift v c) (manyW K V) = manyW K V + c • zeros K V := by
  have gain : ∀ u, PiTensorProduct.map (shift v c) (PiTensorProduct.tprod K
      (Function.update (fun _ => Pi.single 0 1) u (Pi.single 1 1))) =
      PiTensorProduct.tprod K (Function.update (fun _ => Pi.single 0 1) u (Pi.single 1 1)) +
        if u = v then c • zeros K V else 0 := by
    intro u
    rw [PiTensorProduct.map_tprod]
    by_cases h : u = v
    · subst h
      rw [ite_eq_left rfl]
      have moved : (fun i => shift u c i ((Function.update (fun _ => Pi.single 0 1) u
          (Pi.single 1 1) : V → Fin 2 → K) i)) =
          Function.update (fun _ => Pi.single 0 1) u (Pi.single 1 1 + c • Pi.single 0 1) := by
        funext i
        by_cases hi : i = u
        · subst hi
          simp [shift, ← Pi.single_smul]
        · simp [shift, hi]
      rw [moved, MultilinearMap.map_update_add, MultilinearMap.map_update_smul, zeros]
      congr 3
      exact Function.update_eq_self u _
    · rw [ite_eq_right h, add_zero]
      congr 1
      funext i
      by_cases hi : i = v
      · subst hi
        simp [shift, Ne.symm h]
      · simp [shift, hi]
  simp only [manyW, map_sum, gain, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Adding a multiple of `e₀ ⊗ ⋯ ⊗ e₀` does not change the tensor rank, because the shift can
be undone. -/
theorem many_site_w_shift [Nonempty V] (c : K) :
    tensorRank (manyW K V + c • zeros K V) = tensorRank (manyW K V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  apply le_antisymm
  · rw [← map_shift_manyW v c]
    exact tensorRank_map_le _ _
  · have back : PiTensorProduct.map (shift v (-c)) (manyW K V + c • zeros K V) = manyW K V := by
      rw [map_add, map_smul, map_shift_manyW, map_shift_zeros]
      module
    conv_lhs => rw [← back]
    exact tensorRank_map_le _ _

omit [Fintype V] in
/-- A scalar can be moved into one factor. -/
theorem isSumOfSimple_smul [Nonempty V] {r : ℕ} (a : Fin r → K) (u : Fin r → V → Fin 2 → K) :
    IsSumOfSimple (∑ s, a s • PiTensorProduct.tprod K (u s)) r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun s => Function.update (u s) v (a s • u s v), Finset.sum_congr rfl fun s _ => ?_⟩
  rw [MultilinearMap.map_update_smul, Function.update_eq_self]

/-- Apply a linear functional at the last site. -/
noncomputable def contract {n : ℕ} (φ : (Fin 2 → K) →ₗ[K] K) :
    (⨂[K] _ : Fin (n + 1), (Fin 2 → K)) →ₗ[K] ⨂[K] _ : Fin n, (Fin 2 → K) :=
  PiTensorProduct.lift (MultilinearMap.uncurryRight (M := fun _ : Fin (n + 1) => Fin 2 → K)
    ((LinearMap.lsmul K _ |>.flip |>.compr₂ (LinearMap.id) |>.compl₂ φ).compMultilinearMap
      (PiTensorProduct.tprod K)))

theorem contract_tprod {n : ℕ} (φ : (Fin 2 → K) →ₗ[K] K) (x : Fin (n + 1) → Fin 2 → K) :
    contract φ (PiTensorProduct.tprod K x) =
      φ (x (Fin.last n)) • PiTensorProduct.tprod K fun i => x i.castSucc := by
  simp [contract, MultilinearMap.uncurryRight_apply, Fin.init_def]

/-- `W_{n+1} = W_n ⊗ e₀ + e₀ ⊗ ⋯ ⊗ e₀ ⊗ e₁`, after a functional at the last site. -/
theorem contract_manyW {n : ℕ} (φ : (Fin 2 → K) →ₗ[K] K) :
    contract φ (manyW K (Fin (n + 1))) =
      φ (Pi.single 0 1) • manyW K (Fin n) + φ (Pi.single 1 1) • zeros K (Fin n) := by
  rw [manyW, map_sum, Fin.sum_univ_castSucc]
  congr 1
  · rw [manyW, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [contract_tprod, Function.update_of_ne (Fin.castSucc_lt_last v).ne']
    congr 2
    funext i
    by_cases h : i = v
    · subst h; simp
    · simp [h]
  · rw [contract_tprod, Function.update_self, zeros]
    congr 2
    funext i
    rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

omit [DecidableEq V] in
theorem zeros_ne_zero : zeros K V ≠ 0 := by
  intro h
  have entry := congrArg
    (fun T => (Basis.piTensorProduct fun _ : V => Pi.basisFun K (Fin 2)).repr T 0) h
  simp [zeros, Basis.piTensorProduct_repr_tprod_apply] at entry

/-- If `W_{n+1}` is a sum of `m` simple tensors, then `W_n` has tensor rank at most `m - 1`.
The functional vanishes on a last factor `α e₀ + β e₁` with `β ≠ 0`. -/
theorem many_site_w_step {n m : ℕ} (hn : 1 ≤ n) (h : IsSumOfSimple (manyW K (Fin (n + 1))) m) :
    tensorRank (manyW K (Fin n)) + 1 ≤ m := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu⟩ := h
  -- Some last factor is not a multiple of `e₀`.
  obtain ⟨s, hs⟩ : ∃ s, u s (Fin.last n) 1 ≠ 0 := by
    by_contra none
    push Not at none
    have image := contract_manyW (K := K) (n := n) (LinearMap.proj 1)
    rw [hu, map_sum, Finset.sum_eq_zero fun s _ => by
      rw [contract_tprod, LinearMap.proj_apply, none s, zero_smul]] at image
    exact zeros_ne_zero (K := K) (V := Fin n) (by simpa using image.symm)
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := s.pos; omega⟩
  let c := u s (Fin.last n) 0 / u s (Fin.last n) 1
  let φ : (Fin 2 → K) →ₗ[K] K := LinearMap.proj 0 - c • LinearMap.proj 1
  have vanish : φ (u s (Fin.last n)) = 0 := by simp [φ, c, hs]
  have image := contract_manyW (K := K) (n := n) φ
  rw [hu, map_sum, Fin.sum_univ_succAbove _ s, contract_tprod, vanish, zero_smul, zero_add] at image
  simp only [contract_tprod] at image
  have values : φ (Pi.single 0 1) = 1 ∧ φ (Pi.single 1 1) = -c := by simp [φ]
  rw [values.1, values.2, one_smul] at image
  have bound := tensorRank_le (image ▸ isSumOfSimple_smul _ _)
  rw [many_site_w_shift] at bound
  omega

variable (K) in
/-- The tensor rank of `W_n` is `n`. -/
theorem many_site_w_rank_eq (n : ℕ) (hn : 2 ≤ n) : tensorRank (manyW K (Fin n)) = n := by
  have nonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · exact tensorRank_le ⟨_, rfl⟩
  · induction n, hn using Nat.le_induction with
    | base =>
      refine (many_site_w_cuts (V := Fin 2) K {0} (Finset.singleton_nonempty _)
        ⟨1, by decide⟩).symm.trans_le ?_
      exact (isSumOfSimple_tensorRank _).cutRank_le _ _
    | succ n hn ih =>
      have := many_site_w_step (by omega) (isSumOfSimple_tensorRank (manyW K (Fin (n + 1))))
      have := ih ⟨⟨0, by omega⟩⟩
      omega

variable (K) in
/-- `W_n` has tensor rank `n`, although all its cut ranks are `2`. -/
theorem many_site_w_rank (n : ℕ) (hn : 2 ≤ n) : tensorRank (manyW K (Fin n)) = n ∧
    ∀ S : Finset (Fin n), S.Nonempty → (∃ v, v ∉ S) →
      cutRank S (coefficients (fun _ => Pi.basisFun K (Fin 2)) (manyW K (Fin n))) = 2 :=
  ⟨many_site_w_rank_eq K n hn, many_site_w_cuts K⟩

end TensorRank

end ATG.Exercises.ChapterThree
