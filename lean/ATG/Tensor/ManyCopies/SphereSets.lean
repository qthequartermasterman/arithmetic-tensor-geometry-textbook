import ATG.Tensor.ManyCopies
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Large progression-free sets from spheres

For `d ≥ 1`, `M ≥ 2` and `m = (2M)^d - 1`, the integers modulo `m` have a progression-free
subset with at least `M^(d-2) / d` members. The argument follows chapter 4:

1. Among the `M^d` vectors with entries below `M`, many have the same `|v|²`.
2. If `u + v = 2w` on this sphere, then `|u - v|² = 0`, so the sphere has no progression.
3. Read a vector as digits in base `2M`. The entries of `u + v` and `2w` are digits too, so
   `φ(u) + φ(v) = 2 φ(w)` implies `u + v = 2w`.
4. Twice such a number is below `m`, so nothing changes when we pass to remainders.

## Sources

Mathlib proves a version of this theorem in `Mathlib.Combinatorics.Additive.AP.Three.Behrend`.
The steps that agree with the chapter are reused from there:

* `Behrend.box`, `Behrend.sphere`: the vectors with entries below `M`, and those with a given
  sum of squares;
* `Behrend.exists_large_sphere`: step 1, by the same count of the possible values;
* `Behrend.map`: the number with given digits. As an additive map it turns sums of vectors
  into sums of numbers;
* `Behrend.map_injOn`: a number has only one expansion in a given base.

Three steps differ and are proved here as in the chapter. Mathlib obtains step 2 from the
strict convexity of a Euclidean ball, uses base `2M - 1` in step 3, and stays with whole
numbers, so it has no step 4.

`eq_of_natCast_eq` is adapted from `natCast_injective_below` in
`lean/OAI/LinearAlgebra/MatrixMultiplication/JointExtraction/APFree.lean` of openai/math, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache-2.0. The name and layout were changed. That
file also passes to remainders, but starts from Mathlib's sets of whole numbers below `m / 2`.
-/

open scoped BigOperators

namespace ATG.Tensor.ManyCopies

section SphereSets

variable {d M k : ℕ}

/-- **The sphere has no progression.** If `u + v = 2w` and all three vectors have the same sum
of squares `k`, then `|u - v|² = 2|u|² + 2|v|² - |u + v|² = 2k + 2k - 4k = 0`. -/
theorem sphere_no_progression {u v w : Fin d → ℕ} (hu : u ∈ Behrend.sphere d M k)
    (hv : v ∈ Behrend.sphere d M k) (hw : w ∈ Behrend.sphere d M k) (h : u + v = 2 • w) :
    u = v ∧ v = w := by
  have squares : ∀ {x : Fin d → ℕ}, x ∈ Behrend.sphere d M k → ∑ t, (x t : ℤ) ^ 2 = k := by
    intro x hx
    exact_mod_cast (Finset.mem_filter.mp hx).2
  have entries : ∀ t, (u t : ℤ) + v t = 2 * w t := by
    intro t
    have := congrFun h t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  have distance : ∑ t, ((u t : ℤ) - v t) ^ 2 = 0 := by
    calc ∑ t, ((u t : ℤ) - v t) ^ 2
        = ∑ t, (2 * (u t : ℤ) ^ 2 + 2 * (v t : ℤ) ^ 2 - ((u t : ℤ) + v t) ^ 2) :=
          Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t, (2 * (u t : ℤ) ^ 2 + 2 * (v t : ℤ) ^ 2 - 4 * (w t : ℤ) ^ 2) :=
          Finset.sum_congr rfl fun t _ => by rw [entries]; ring
      _ = 2 * k + 2 * k - 4 * k := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, squares hu, squares hv, squares hw]
      _ = 0 := by ring
  have zero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp distance
  have equal : ∀ t, (u t : ℤ) = v t := fun t =>
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (zero t (Finset.mem_univ t)))
  constructor <;> funext t
  · exact_mod_cast equal t
  · have := entries t
    have := equal t
    omega

/-- **Adding numbers is adding vectors.** The entries of `u + v` and of `2w` are at most
`2M - 2`, so they are digits in base `2M`, and a number has only one expansion. -/
theorem digits_add {u v w : Fin d → ℕ} (hu : ∀ t, u t < M) (hv : ∀ t, v t < M)
    (hw : ∀ t, w t < M)
    (h : Behrend.map (2 * M) u + Behrend.map (2 * M) v = 2 * Behrend.map (2 * M) w) :
    u + v = 2 • w := by
  refine Behrend.map_injOn (d := 2 * M) (fun t => ?_) (fun t => ?_) ?_
  · have := hu t
    have := hv t
    simp only [Pi.add_apply]
    omega
  · have := hw t
    simp only [Pi.smul_apply, smul_eq_mul]
    omega
  · rw [map_add, map_nsmul, h, smul_eq_mul]

/-- Twice the number of a vector is below `m = (2M)^d - 1`, because the digit `2M - 2` is
smaller than `2M - 1`. -/
theorem two_mul_digits_lt (hd : 1 ≤ d) (hM : 1 ≤ M) {v : Fin d → ℕ} (hv : ∀ t, v t < M) :
    2 * Behrend.map (2 * M) v < (2 * M) ^ d - 1 := by
  have nonempty : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have geometric : ∑ t : Fin d, (2 * M - 1) * (2 * M) ^ (t : ℕ) = (2 * M) ^ d - 1 := by
    have sum := geom_sum_mul_add (2 * M - 1) d
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * M)] at sum
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => (2 * M) ^ t), mul_comm]
    omega
  calc 2 * Behrend.map (2 * M) v = ∑ t : Fin d, 2 * v t * (2 * M) ^ (t : ℕ) := by
        rw [Behrend.map_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ < ∑ t : Fin d, (2 * M - 1) * (2 * M) ^ (t : ℕ) := by
        refine Finset.sum_lt_sum_of_nonempty nonempty fun t _ => ?_
        have := hv t
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (2 * M) ^ d - 1 := geometric

/-- Whole numbers below `m` that agree modulo `m` are equal. -/
theorem eq_of_natCast_eq {m a b : ℕ} (ha : a < m) (hb : b < m) (h : (a : ZMod m) = b) :
    a = b := by
  have values := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at values

/-- The remainders modulo `(2M)^d - 1` of the numbers that come from one sphere. -/
def sphereSet (d M k : ℕ) : Finset (ZMod ((2 * M) ^ d - 1)) :=
  (Behrend.sphere d M k).image fun v => ((Behrend.map (2 * M) v : ℕ) : ZMod ((2 * M) ^ d - 1))

theorem entry_lt {v : Fin d → ℕ} (hv : v ∈ Behrend.sphere d M k) (t : Fin d) : v t < M :=
  Behrend.mem_box.mp (Behrend.sphere_subset_box hv) t

/-- Different vectors of the sphere give different remainders. -/
theorem card_sphereSet (hd : 1 ≤ d) (hM : 1 ≤ M) (k : ℕ) :
    (sphereSet d M k).card = (Behrend.sphere d M k).card := by
  refine Finset.card_image_of_injOn fun u hu v hv h => ?_
  have hu' := two_mul_digits_lt hd hM (entry_lt hu)
  have hv' := two_mul_digits_lt hd hM (entry_lt hv)
  refine Behrend.map_injOn (d := 2 * M) (fun t => ?_) (fun t => ?_)
    (eq_of_natCast_eq (by omega) (by omega) h)
  · have := entry_lt hu t
    omega
  · have := entry_lt hv t
    omega

/-- **Pass to remainders.** Both sides of `φ(u) + φ(v) = 2 φ(w)` are below `m`. If they agree
modulo `m`, they are equal, so `u + v = 2w` and the vectors agree. -/
theorem sphereSet_progressionFree (hd : 1 ≤ d) (hM : 1 ≤ M) (k : ℕ) :
    ProgressionFree (sphereSet d M k) := by
  intro x hx y hy z hz h
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hu' := two_mul_digits_lt hd hM (entry_lt hu)
  have hv' := two_mul_digits_lt hd hM (entry_lt hv)
  have hw' := two_mul_digits_lt hd hM (entry_lt hw)
  have numbers : Behrend.map (2 * M) u + Behrend.map (2 * M) v = 2 * Behrend.map (2 * M) w := by
    refine eq_of_natCast_eq (m := (2 * M) ^ d - 1) (by omega) hw' ?_
    rw [Nat.cast_add, Nat.cast_mul, h, nsmul_eq_mul]
  obtain ⟨rfl, rfl⟩ := sphere_no_progression hu hv hw
    (digits_add (entry_lt hu) (entry_lt hv) (entry_lt hw) numbers)
  exact ⟨rfl, rfl⟩

/-- **Large progression-free sets.** The exponent `d - 2` is an integer, because it is negative
for `d = 1`. -/
theorem behrend_sets (hd : 1 ≤ d) (hM : 2 ≤ M) :
    ∃ B : Finset (ZMod ((2 * M) ^ d - 1)), ProgressionFree B ∧
      (M : ℝ) ^ ((d : ℤ) - 2) / d ≤ B.card := by
  obtain ⟨k, large⟩ := Behrend.exists_large_sphere d M
  refine ⟨sphereSet d M k, sphereSet_progressionFree hd (by omega) k, ?_⟩
  rw [card_sphereSet hd (by omega)]
  refine le_of_eq_of_le ?_ large
  have hM' : (M : ℝ) ≠ 0 := by positivity
  rw [zpow_sub₀ hM', zpow_natCast]
  push_cast
  rw [div_div, mul_comm (d : ℝ)]
  norm_cast

end SphereSets

end ATG.Tensor.ManyCopies
