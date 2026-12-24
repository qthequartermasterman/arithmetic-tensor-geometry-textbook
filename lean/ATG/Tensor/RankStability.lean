import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a perturbed identity matrix

Rank can drop under a small change, but only slowly. If `E` is an `r × r` matrix,
then `rank (1 - E) ≥ r - ‖E‖²`, where `‖E‖²` is the sum of the squared absolute
values of the entries (the squared Frobenius norm).

The argument is the third step in the proof of Theorem 2.1 of *Arithmetic Tensor
Geometry* (OpenAI, December 2026):

1. On the kernel of `1 - E`, the matrix `E` acts as the identity.
2. An orthonormal basis `w₁, …, wₖ` of the kernel therefore satisfies
   `Σ ‖E wₗ‖² = k`.
3. Row by row, Bessel's inequality bounds the same sum by `‖E‖²`.
4. So `k ≤ ‖E‖²`, and rank–nullity gives the claim.
-/

open scoped BigOperators InnerProductSpace

namespace ATG.Tensor.RankStability

variable {𝕜 n : Type} [RCLike 𝕜] [Fintype n]

/-- The squared Frobenius norm: the sum of the squared sizes of the entries. -/
def frobeniusSq (E : Matrix n n 𝕜) : ℝ := ∑ i, ∑ j, ‖E i j‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- `frobeniusSq` is the square of Mathlib's Frobenius norm. -/
theorem frobeniusSq_eq_norm_sq (E : Matrix n n 𝕜) : frobeniusSq E = ‖E‖ ^ 2 := by
  have nonneg : 0 ≤ ∑ i, ∑ j, ‖E i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul nonneg]
  norm_num [frobeniusSq]

/-- **Bessel, row by row.** The images of an orthonormal family under `E` have
total squared length at most `‖E‖²`. -/
theorem sum_norm_sq_mulVec_le {ι : Type} [Fintype ι] (E : Matrix n n 𝕜)
    {w : ι → EuclideanSpace 𝕜 n} (hw : Orthonormal 𝕜 w) :
    ∑ l, ∑ i, ‖E.mulVec (w l).ofLp i‖ ^ 2 ≤ frobeniusSq E := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  -- The `i`-th coordinate of `E w` is the inner product of `w` with a row of `E`.
  let row : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j => star (E i j)
  have coordinate (l : ι) : ‖E.mulVec (w l).ofLp i‖ = ‖⟪w l, row⟫_𝕜‖ := by
    rw [← norm_inner_symm]
    congr 1
    simp [row, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have length : ‖row‖ ^ 2 = ∑ j, ‖E i j‖ ^ 2 := by
    simp [row, EuclideanSpace.norm_sq_eq]
  simp only [coordinate]
  rw [← length]
  exact hw.sum_inner_products_le row

variable [DecidableEq n]

/-- The kernel of `1 - E` has dimension at most `‖E‖²`. -/
theorem finrank_ker_le (E : Matrix n n 𝕜) :
    (Module.finrank 𝕜 (LinearMap.ker (1 - E).mulVecLin) : ℝ) ≤ frobeniusSq E := by
  -- View the kernel inside Euclidean space and choose an orthonormal basis.
  let e := (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 n) := (LinearMap.ker (1 - E).mulVecLin).map e.toLinearMap
  have dimension : Module.finrank 𝕜 W = Module.finrank 𝕜 (LinearMap.ker (1 - E).mulVecLin) :=
    LinearEquiv.finrank_map_eq e _
  let basis := stdOrthonormalBasis 𝕜 W
  let w : Fin (Module.finrank 𝕜 W) → EuclideanSpace 𝕜 n := fun l => basis l
  have hw : Orthonormal 𝕜 w := basis.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have fixed (l) : E.mulVec (w l).ofLp = (w l).ofLp := by
    obtain ⟨v, hv, hvw⟩ := (basis l).property
    have : (w l).ofLp = v := by
      change (basis l : EuclideanSpace 𝕜 n).ofLp = v
      rw [← hvw]; rfl
    rw [this]
    have zero : (1 - E).mulVec v = 0 := hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at zero
    exact zero.symm
  have unit (l) : ∑ i, ‖(w l).ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hw.1 l, one_pow]
  have total := sum_norm_sq_mulVec_le E hw
  simp only [fixed, unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at total
  rwa [dimension] at total

/-- **Rank of a perturbed identity.** If `E` has squared Frobenius norm `‖E‖²`,
then `1 - E` has rank at least `r - ‖E‖²`, where `r` is the size of the matrix. -/
theorem card_sub_frobeniusSq_le_rank (E : Matrix n n 𝕜) :
    (Fintype.card n : ℝ) - frobeniusSq E ≤ (1 - E).rank := by
  have nullity := LinearMap.finrank_range_add_finrank_ker (1 - E).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at nullity
  have split : ((1 - E).rank : ℝ) + Module.finrank 𝕜 (LinearMap.ker (1 - E).mulVecLin) =
      Fintype.card n := by
    exact_mod_cast nullity
  linarith [finrank_ker_le E]

/-- The form used for Theorem 2.1: a relative error `ε` costs at most the
fraction `ε²` of the rank. -/
theorem relative_error_rank (E : Matrix n n 𝕜) (ε : ℝ)
    (h : frobeniusSq E ≤ ε ^ 2 * Fintype.card n) :
    (1 - ε ^ 2) * Fintype.card n ≤ (1 - E).rank := by
  linarith [card_sub_frobeniusSq_le_rank E]

end ATG.Tensor.RankStability
