import ATG.Tensor.PriceSystems.SpectralPoints
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Flattening ranks are spectral points
-/

open scoped BigOperators Kronecker

namespace ATG.Tensor.PriceSystems

open ATG.Tensor.ExactNetwork
open ATG.Tensor.ManyCopies (siteProduct)

/-! ## The rank of a Kronecker product -/

section Kronecker

variable {K : Type} [Field K]

/-- A matrix of rank `r` is `P * Q`, where `P` has `r` columns and a left inverse, and `Q` has
`r` rows and a right inverse. The columns of `P` are a basis of the column space of `M`, and `Q`
records how each column of `M` is made from them. -/
theorem exists_rank_factorization {R C : Type} [Fintype R] [DecidableEq R] [Fintype C]
    [DecidableEq C] (M : Matrix R C K) {r : ℕ} (hr : M.rank = r) :
    ∃ (P : Matrix R (Fin r) K) (Q : Matrix (Fin r) C K)
      (L : Matrix (Fin r) R K) (R' : Matrix C (Fin r) K),
      M = P * Q ∧ L * P = 1 ∧ Q * R' = 1 := by
  let b : Module.Basis (Fin r) K (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq K _ hr
  let P : Matrix R (Fin r) K := fun i s => (b s : R → K) i
  let column (j : C) : LinearMap.range M.mulVecLin := ⟨M.col j, Pi.single j 1, by simp⟩
  let Q : Matrix (Fin r) C K := fun s j => b.repr (column j) s
  have product : M = P * Q := by
    ext i j
    calc M i j = ((∑ s, b.repr (column j) s • b s : LinearMap.range M.mulVecLin) : R → K) i := by
          rw [b.sum_repr]
          rfl
      _ = ∑ s, P i s * Q s j := by
          rw [Submodule.coe_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ = (P * Q) i j := (Matrix.mul_apply ..).symm
  have rankP : r ≤ P.rank :=
    (hr.symm.trans (congrArg Matrix.rank product)).trans_le (Matrix.rank_mul_le_left _ _)
  have rankQ : r ≤ Q.rank :=
    (hr.symm.trans (congrArg Matrix.rank product)).trans_le (Matrix.rank_mul_le_right _ _)
  -- The columns of `P` are independent, so `P` has a left inverse.
  have injective : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := P.mulVecLin.finrank_range_add_finrank_ker
    have : Module.finrank K (LinearMap.range P.mulVecLin) = P.rank := rfl
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at *
    omega
  -- The rows of `Q` are independent, so `Q` has a right inverse.
  have surjective : Function.Surjective Q.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    exact (Module.finrank_fin_fun K).trans_le rankQ
  obtain ⟨l, hl⟩ := P.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  obtain ⟨s, hs⟩ := Q.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surjective)
  refine ⟨P, Q, LinearMap.toMatrix' l, LinearMap.toMatrix' s, product, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hs

/-- **Rank of a Kronecker product.** With `M = P Q` and `N = P' Q'`, the product
`(P ⊗ P') (Q ⊗ Q')` bounds the rank from above, and the inverses on both sides turn `M ⊗ N` into
an identity matrix. -/
theorem rank_kronecker {R C R' C' : Type} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (M : Matrix R C K) (N : Matrix R' C' K) : (M ⊗ₖ N).rank = M.rank * N.rank := by
  classical
  generalize hr : M.rank = r
  generalize hr' : N.rank = r'
  obtain ⟨P, Q, L, S, hM, hL, hS⟩ := exists_rank_factorization M hr
  obtain ⟨P', Q', L', S', hN, hL', hS'⟩ := exists_rank_factorization N hr'
  have factor : M ⊗ₖ N = (P ⊗ₖ P') * (Q ⊗ₖ Q') := by
    rw [hM, hN, Matrix.mul_kronecker_mul]
  have identity : (L ⊗ₖ L') * (M ⊗ₖ N) * (S ⊗ₖ S') = 1 := by
    have left : (L ⊗ₖ L') * (P ⊗ₖ P') = 1 := by
      rw [← Matrix.mul_kronecker_mul, hL, hL', Matrix.one_kronecker_one]
    rw [factor, ← Matrix.mul_assoc, left, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hS, hS',
      Matrix.one_kronecker_one]
  apply le_antisymm
  · rw [factor]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
    simp
  · calc r * r' = (1 : Matrix (Fin r × Fin r') (Fin r × Fin r') K).rank := by
          rw [Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (M ⊗ₖ N).rank := by
          rw [← identity]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Kronecker

end ATG.Tensor.PriceSystems
