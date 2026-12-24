import ATG.Geometry.MeanWidth
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian directions give the same mean width

The mean width can also be computed by looking along a random Gaussian vector. For the
corners of a convex circuit both averages are half the perimeter, because around the
circuit every linear function rises once and falls once (`steps_eq_two_extent`). Only
the average for a single segment has to be computed.

## Source

`normalized_integral_abs_gaussianReal`, `normalized_integral_abs_inner` and
`integral_precomp_neg` are adapted from the OpenAI Math Release, Apache License 2.0:

* https://github.com/openai/math at revision `25d68c071b4859f800ddbe07a3d51f37830104d2`,
  `lean/OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` and `TriangleWidth.lean`.

Changes: new namespace and comments, the plane in place of a general inner product
space, and a public `integral_precomp_neg`. The definition `gaussianWidth` is the
upstream `meanWidth`. The theorem for convex circuits is new and replaces the upstream
theorem for three points.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ATG.Geometry.GaussianWidth

open PlanarPrice MeanWidth

/-- The standard Gaussian has `√(2π) E|X| = 2`. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * Real.pi) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * Real.exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * Real.exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

/-- A segment: the projection of a Gaussian vector to `x` is Gaussian of size `‖x‖`. -/
theorem normalized_integral_abs_inner (x : Plane) :
    √(2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian Plane) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian Plane).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian Plane)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian Plane).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

/-- A direction and its opposite are equally likely. -/
theorem integral_precomp_neg (f : Plane → ℝ) (hf : AEStronglyMeasurable f (stdGaussian Plane)) :
    (∫ u, f (-u) ∂(stdGaussian Plane)) = ∫ u, f u ∂(stdGaussian Plane) := by
  let e : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian Plane).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- `√(2π)` times the expected largest value of `⟪u, x⟫` for `x` in `S`, for a standard
Gaussian vector `u`. -/
noncomputable def gaussianWidth (S : Finset Plane) : ℝ :=
  √(2 * Real.pi) * ∫ u, high S (innerSL ℝ u) ∂(stdGaussian Plane)

theorem integrable_high {S : Finset Plane} (hS : S.Nonempty) :
    Integrable (fun u => high S (innerSL ℝ u)) (stdGaussian Plane) := by
  have heq : (fun u : Plane => high S (innerSL ℝ u)) = S.sup' hS fun x u => ⟪u, x⟫ := by
    funext u
    rw [high, dite_eq_left hS, Finset.sup'_apply]
    rfl
  rw [heq]
  refine Finset.sup'_induction hS _
    (p := fun f : Plane → ℝ => Integrable f (stdGaussian Plane))
    (fun _ hf _ hg => hf.sup hg) (fun x _ => ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian Plane)).inner_const x

theorem low_eq_neg_high {S : Finset Plane} (hS : S.Nonempty) (u : Plane) :
    low S (innerSL ℝ u) = -high S (innerSL ℝ (-u)) := by
  obtain ⟨x, hx, ex⟩ := exists_high hS (innerSL ℝ (-u))
  obtain ⟨y, hy, ey⟩ := exists_low hS (innerSL ℝ u)
  have h1 := low_le (f := innerSL ℝ u) hx
  have h2 := le_high (f := innerSL ℝ (-u)) hy
  rw [ex, ey] at *
  simp only [innerSL_apply_apply, inner_neg_left] at *
  linarith

/-- For a convex circuit, Gaussian directions also give half the perimeter. -/
theorem gaussianWidth_eq_half_perimeter {v : ℕ → Plane} {n : ℕ} (hv : IsConvexCircuit v n) :
    gaussianWidth ((range n).image v) = (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 := by
  have hS : ((range n).image v).Nonempty := ⟨v 0, mem_image_of_mem _ (mem_range.mpr hv.pos)⟩
  set S := (range n).image v
  have hi := integrable_high hS
  have flip := integral_precomp_neg (fun u => high S (innerSL ℝ u)) hi.aestronglyMeasurable
  have hi' : Integrable (fun u => high S (innerSL ℝ (-u))) (stdGaussian Plane) := by
    have e : (fun u => high S (innerSL ℝ (-u))) = fun u => -low S (innerSL ℝ u) := by
      funext u; rw [low_eq_neg_high hS, neg_neg]
    have m := stdGaussian_map (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane)
    have := hi
    rw [← m] at this
    exact this.comp_measurable (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane).continuous.measurable
  have steps : ∀ u : Plane, ∑ i ∈ range n, |⟪u, v i - v (i + 1)⟫| =
      2 * (high S (innerSL ℝ u) + high S (innerSL ℝ (-u))) := by
    intro u
    have h := steps_eq_two_extent hv (innerSL ℝ u)
    rw [extent, low_eq_neg_high hS, sub_neg_eq_add] at h
    simpa only [innerSL_apply_apply, inner_sub_right] using h
  have abs_int : ∀ x : Plane, Integrable (fun u : Plane => |⟪u, x⟫|) (stdGaussian Plane) :=
    fun x => ((IsGaussian.integrable_fun_id (μ := stdGaussian Plane)).inner_const x).abs
  have total := congrArg (fun g : Plane → ℝ => ∫ u, g u ∂(stdGaussian Plane)) (funext steps)
  simp only at total
  rw [integral_finsetSum _ fun i _ => abs_int _, integral_const_mul, integral_add hi hi', flip]
    at total
  have scaled := congrArg (√(2 * Real.pi) * ·) total
  simp only [mul_sum, normalized_integral_abs_inner, ← dist_eq_norm] at scaled
  rw [← mul_sum] at scaled
  rw [gaussianWidth]; linarith

/-- The two averages agree on the corners of a convex circuit. -/
theorem gaussianWidth_eq_meanWidth {v : ℕ → Plane} {n : ℕ} (hv : IsConvexCircuit v n) :
    gaussianWidth ((range n).image v) = meanWidth ((range n).image v) := by
  rw [gaussianWidth_eq_half_perimeter hv, meanWidth_eq_half_perimeter hv]

end ATG.Geometry.GaussianWidth
