import ATG.Geometry.MeanWidth
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Exercise solutions for the chapter on perimeter and mean width

A theorem that states an exercise, or one of its parts, has the checked solution as its
proof, which follows the written solution. Helper lemmas come first.

No exercise requires a reader to use Lean.
-/

open Finset MeasureTheory

namespace ATG.Exercises.MeanWidth

open ATG.Geometry.PlanarPrice ATG.Geometry.MeanWidth

/-! ### Reading off the largest and the smallest position -/

section Helpers

variable {S : Finset Plane} {f : Plane →L[ℝ] ℝ}

theorem high_eq {x : Plane} (hx : x ∈ S) (top : ∀ y ∈ S, f y ≤ f x) : high S f = f x := by
  obtain ⟨y, hy, e⟩ := exists_high ⟨x, hx⟩ f
  exact le_antisymm (e ▸ top y hy) (le_high hx)

theorem low_eq {x : Plane} (hx : x ∈ S) (bottom : ∀ y ∈ S, f x ≤ f y) : low S f = f x := by
  obtain ⟨y, hy, e⟩ := exists_low ⟨x, hx⟩ f
  exact le_antisymm (low_le hx) (e ▸ bottom y hy)

/-- The difference of two positions is at most the width. -/
theorem sub_le_width {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (θ : ℝ) :
    coord θ x - coord θ y ≤ width S θ :=
  sub_le_sub (le_high hx) (low_le hy)

/-- The two ends of a shadow. -/
theorem exists_ends (hS : S.Nonempty) (θ : ℝ) :
    ∃ x ∈ S, ∃ y ∈ S, width S θ = coord θ x - coord θ y ∧
      ∀ z ∈ S, coord θ y ≤ coord θ z ∧ coord θ z ≤ coord θ x := by
  obtain ⟨x, hx, ex⟩ := exists_high hS (coord θ)
  obtain ⟨y, hy, ey⟩ := exists_low hS (coord θ)
  exact ⟨x, hx, y, hy, by rw [width, extent, ex, ey],
    fun z hz => ⟨ey ▸ low_le hz, ex ▸ le_high hz⟩⟩

/-- To find a width, it is enough to name the two ends. -/
theorem width_eq {x y : Plane} {θ : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (ends : ∀ z ∈ S, coord θ y ≤ coord θ z ∧ coord θ z ≤ coord θ x) :
    width S θ = coord θ x - coord θ y := by
  rw [width, extent, high_eq hx fun z hz => (ends z hz).2, low_eq hy fun z hz => (ends z hz).1]

/-- A position is at most the distance from the origin. -/
theorem abs_coord_le (θ : ℝ) (x : Plane) : |coord θ x| ≤ ‖x‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, coord_apply, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg (Real.cos θ * x 1 - Real.sin θ * x 0), Real.sin_sq_add_cos_sq θ]

theorem integral_width (S : Finset Plane) :
    ∫ θ in (0 : ℝ)..Real.pi, width S θ = 2 * meanWidth S := by
  rw [meanWidth]; ring

end Helpers

/-! ### Section 1: measuring a shadow -/

/-- The shadows of the segment from `(0, 0)` to `(3, 4)`: lengths `3` and `4` in the two
coordinate directions, largest length `5`, mean width `5`. -/
theorem shadow_of_segment :
    width {!₂[0, 0], !₂[3, 4]} 0 = 3 ∧ width {!₂[0, 0], !₂[3, 4]} (Real.pi / 2) = 4 ∧
      (∀ θ, width {!₂[0, 0], !₂[3, 4]} θ ≤ 5) ∧ (∃ θ, width {!₂[0, 0], !₂[3, 4]} θ = 5) ∧
      meanWidth {!₂[0, 0], !₂[3, 4]} = 5 := by
  have length : ‖(!₂[0, 0] - !₂[3, 4] : Plane)‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, fun θ => ?_, ⟨Real.arccos (3 / 5), ?_⟩, ?_⟩
  · rw [width_pair, coord_apply]; norm_num
  · rw [width_pair, coord_apply]; norm_num
  · rw [width_pair, ← length]; exact abs_coord_le _ _
  · rw [width_pair, coord_apply, Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos,
      show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [meanWidth_pair, dist_eq_norm, length]

/-- Of three points on a line, only the middle one can be left out. -/
theorem points_on_a_line :
    meanWidth {!₂[0, 0], !₂[1, 0], !₂[3, 0]} = 3 ∧ meanWidth {!₂[0, 0], !₂[3, 0]} = 3 ∧
      meanWidth {!₂[0, 0], !₂[1, 0]} = 1 ∧ meanWidth {!₂[1, 0], !₂[3, 0]} = 2 := by
  have two : ∀ s t : ℝ, meanWidth {!₂[s, 0], !₂[t, 0]} = |s - t| := by
    intro s t
    rw [meanWidth_pair, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]
  have ends : meanWidth {!₂[0, 0], !₂[3, 0]} = 3 := by rw [two]; norm_num
  refine ⟨le_antisymm ?_ ?_, ends, by rw [two]; norm_num, by rw [two]; norm_num⟩
  · -- The middle point lies in the convex hull of the other two.
    refine (meanWidth_le_of_subset_hull ?_ ?_).trans_eq ends
    · exact ⟨!₂[0, 0], by simp⟩
    intro p hp
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · rw [coe_pair, convexHull_pair]
      refine ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp
    · exact subset_convexHull ℝ _ (by simp)
  · refine ends.symm.trans_le (meanWidth_mono ⟨!₂[0, 0], by simp⟩ ?_)
    intro p; simp only [mem_insert, mem_singleton]; tauto

/-- The shadows of the unit square. The largest position adds the positive ones among
`cos θ` and `sin θ`, and the smallest adds the negative ones. -/
theorem square_by_hand :
    (∀ θ, width {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} θ = |Real.cos θ| + |Real.sin θ|) ∧
      meanWidth {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} = 2 := by
  have shadow : ∀ θ, width {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} θ =
      |Real.cos θ| + |Real.sin θ| := by
    intro θ
    rcases le_total 0 (Real.cos θ) with c | c <;> rcases le_total 0 (Real.sin θ) with s | s
    · rw [width_eq (x := !₂[1, 1]) (y := !₂[0, 0]) (by simp) (by simp)
        (by simp [coord_apply, c, s, add_nonneg])]
      simp [coord_apply, abs_of_nonneg, c, s]
    · rw [width_eq (x := !₂[1, 0]) (y := !₂[0, 1]) (by simp) (by simp)
        (by simp [coord_apply, c, s]; linarith)]
      simp [coord_apply, abs_of_nonneg, abs_of_nonpos, c, s, sub_eq_add_neg]
    · rw [width_eq (x := !₂[0, 1]) (y := !₂[1, 0]) (by simp) (by simp)
        (by simp [coord_apply, c, s]; linarith)]
      simp [coord_apply, abs_of_nonneg, abs_of_nonpos, c, s]; ring
    · rw [width_eq (x := !₂[0, 0]) (y := !₂[1, 1]) (by simp) (by simp)
        (by simp [coord_apply, c, s, add_nonpos])]
      simp [coord_apply, abs_of_nonpos, c, s]; ring
  refine ⟨shadow, ?_⟩
  have h1 := integral_abs_coord !₂[1, 0]
  have h2 := integral_abs_coord !₂[0, 1]
  simp only [coord_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two] at h1 h2
  norm_num at h1 h2
  simp only [meanWidth, shadow]
  rw [intervalIntegral.integral_add (Real.continuous_cos.abs.intervalIntegrable _ _)
    (Real.continuous_sin.abs.intervalIntegrable _ _), h1, h2]
  norm_num

/-- For a segment of length one the plain average is `2 / π`. The integral itself is `2`,
as the lemma on segments says, and the mean width is half of that. -/
theorem plain_average {a b : Plane} (h : dist a b = 1) :
    (∫ θ in (0 : ℝ)..Real.pi, width {a, b} θ) / Real.pi = 2 / Real.pi ∧
      ∫ θ in (0 : ℝ)..Real.pi, width {a, b} θ = 2 ∧ meanWidth {a, b} = 1 ∧
      meanWidth {a, b} =
        Real.pi / 2 * ((∫ θ in (0 : ℝ)..Real.pi, width {a, b} θ) / Real.pi) := by
  have total : ∫ θ in (0 : ℝ)..Real.pi, width {a, b} θ = 2 := by
    rw [integral_width, meanWidth_pair, h]; norm_num
  have := Real.pi_ne_zero
  refine ⟨by rw [total], total, by rw [meanWidth_pair, h], ?_⟩
  rw [total, meanWidth_pair, h]; field_simp

/-- A translation moves every position by the same number. -/
theorem translate {V : Finset Plane} (hV : V.Nonempty) (a : Plane) :
    meanWidth (V.image fun x => x + a) = meanWidth V := by
  have same : ∀ θ, width (V.image fun x => x + a) θ = width V θ := by
    intro θ
    obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends hV θ
    rw [e, width_eq (mem_image_of_mem (fun x => x + a) hx) (mem_image_of_mem (fun x => x + a) hy)
      (forall_mem_image.mpr fun z hz => by simpa using ends z hz)]
    simp
  simp only [meanWidth, same]

/-- The rotation about the origin by the angle `β`. -/
noncomputable def turned (β : ℝ) (x : Plane) : Plane :=
  !₂[Real.cos β * x 0 - Real.sin β * x 1, Real.sin β * x 0 + Real.cos β * x 1]

/-- The position of a rotated point in the direction `θ` is that of the original point in
the direction `θ - β`. -/
theorem coord_turned (β θ : ℝ) (x : Plane) : coord θ (turned β x) = coord (θ - β) x := by
  simp only [coord_apply, turned, Real.cos_sub, Real.sin_sub]
  simp; ring

theorem width_turned {V : Finset Plane} (hV : V.Nonempty) (β θ : ℝ) :
    width (V.image (turned β)) θ = width V (θ - β) := by
  obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends hV (θ - β)
  rw [e, width_eq (mem_image_of_mem (turned β) hx) (mem_image_of_mem (turned β) hy)
    (by simpa [forall_mem_image, coord_turned] using ends)]
  simp only [coord_turned]

/-- Half a turn reverses the shadow and keeps its length. -/
theorem width_periodic {V : Finset Plane} (hV : V.Nonempty) :
    Function.Periodic (width V) Real.pi := by
  intro θ
  have flip : ∀ z, coord (θ + Real.pi) z = -coord θ z := by
    intro z; simp only [coord_apply, Real.cos_add_pi, Real.sin_add_pi]; ring
  obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends hV θ
  rw [e, width_eq hy hx fun z hz => by
    rw [flip, flip, flip]; exact ⟨neg_le_neg (ends z hz).2, neg_le_neg (ends z hz).1⟩]
  rw [flip, flip]; ring

/-- A rotation shifts the directions, and the shadow length repeats after `π`. -/
theorem rotate {V : Finset Plane} (hV : V.Nonempty) (β : ℝ) :
    meanWidth (V.image (turned β)) = meanWidth V := by
  simp only [meanWidth, width_turned hV]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => width V θ) β]
  have := (width_periodic hV).intervalIntegral_add_eq (0 - β) 0
  rw [show Real.pi - β = 0 - β + Real.pi by ring, this, zero_add]

/-- Multiplying by `c ≥ 0` keeps the order of the positions. -/
theorem scale {V : Finset Plane} (hV : V.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    meanWidth (V.image fun x => c • x) = c * meanWidth V := by
  have scaled : ∀ θ, width (V.image fun x => c • x) θ = c * width V θ := by
    intro θ
    obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends hV θ
    rw [e, width_eq (mem_image_of_mem (fun x => c • x) hx) (mem_image_of_mem (fun x => c • x) hy)]
    · simp only [map_smul, smul_eq_mul]; ring
    · simp only [forall_mem_image, map_smul, smul_eq_mul]
      exact fun z hz => ⟨mul_le_mul_of_nonneg_left (ends z hz).1 hc,
        mul_le_mul_of_nonneg_left (ends z hz).2 hc⟩
  simp only [meanWidth, scaled, intervalIntegral.integral_const_mul]; ring

/-- The three parts together: translations and rotations keep the mean width, and
multiplying by `c ≥ 0` multiplies it by `c`. -/
theorem moving_the_plane {V : Finset Plane} (hV : V.Nonempty) :
    (∀ a, meanWidth (V.image fun x => x + a) = meanWidth V) ∧
      (∀ β, meanWidth (V.image (turned β)) = meanWidth V) ∧
      ∀ c, 0 ≤ c → meanWidth (V.image fun x => c • x) = c * meanWidth V :=
  ⟨translate hV, rotate hV, fun _ hc => scale hV hc⟩

/-- The unit vector in the direction `θ`. -/
noncomputable def direction (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

theorem coord_direction (θ : ℝ) : coord θ (direction θ) = 1 := by
  simp only [coord_apply, direction]
  simp; linarith [Real.sin_sq_add_cos_sq θ, sq (Real.cos θ), sq (Real.sin θ)]

theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [direction]

/-- Every shadow of a disc is an interval of length `2 r`. So its mean width, half the
integral of the shadow lengths, is `π r`, which is half the circumference `2 π r`. -/
theorem disc_width (a : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (∀ θ, volume.real (coord θ '' Metric.closedBall a r) = 2 * r) ∧
      (∫ θ in (0 : ℝ)..Real.pi, volume.real (coord θ '' Metric.closedBall a r)) / 2 =
        2 * Real.pi * r / 2 := by
  have shadow : ∀ θ, volume.real (coord θ '' Metric.closedBall a r) = 2 * r := by
    intro θ
    have interval : coord θ '' Metric.closedBall a r = Set.Icc (coord θ a - r) (coord θ a + r) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : |coord θ (x - a)| ≤ r := (abs_coord_le θ (x - a)).trans (by rwa [← dist_eq_norm])
        rw [map_sub, abs_le] at this
        constructor <;> linarith [this.1, this.2]
      · intro hp
        refine ⟨a + (p - coord θ a) • direction θ, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_direction,
            mul_one, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hp.1, hp.2]
        · rw [map_add, map_smul, coord_direction, smul_eq_mul]; ring
    rw [interval, Real.volume_real_Icc_of_le (by linarith)]; ring
  refine ⟨shadow, ?_⟩
  simp only [shadow, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Two different points already have positive mean width. -/
theorem zero_width {V : Finset Plane} (hV : V.Nonempty) (h : meanWidth V = 0) :
    ∃ a, V = {a} := by
  obtain ⟨a, ha⟩ := hV
  refine ⟨a, eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => ?_⟩⟩
  have pair : ({b, a} : Finset Plane) ⊆ V := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hb, ha⟩
  have := meanWidth_mono ⟨b, by simp⟩ pair
  rw [meanWidth_pair, h] at this
  exact dist_le_zero.mp this

/-- The mean width lies between the largest distance `D` and `π / 2` times it. -/
theorem diameter_bounds {V : Finset Plane} {D : ℝ} (attained : ∃ a ∈ V, ∃ b ∈ V, dist a b = D)
    (largest : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D) :
    D ≤ meanWidth V ∧ meanWidth V ≤ Real.pi / 2 * D := by
  obtain ⟨a, ha, b, hb, e⟩ := attained
  constructor
  · have pair : ({a, b} : Finset Plane) ⊆ V := by
      simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha, hb⟩
    rw [← e, ← meanWidth_pair]
    exact meanWidth_mono ⟨a, by simp⟩ pair
  · have bound : ∀ θ, width V θ ≤ D := by
      intro θ
      obtain ⟨x, hx, y, hy, e, -⟩ := exists_ends ⟨a, ha⟩ θ
      rw [e, ← map_sub]
      exact (le_abs_self _).trans ((abs_coord_le θ _).trans (by
        rw [← dist_eq_norm]; exact largest x hx y hy))
    have := integral_mono (continuous_width V) continuous_const bound
    rw [integral_width, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

open Pointwise in
/-- The largest position of a sum is the sum of the two largest, and similarly for the
smallest. The corners of a rectangle are a sum of two segments. -/
theorem sum_of_sets :
    (∀ V W : Finset Plane, V.Nonempty → W.Nonempty →
      meanWidth (V + W) = meanWidth V + meanWidth W) ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        meanWidth {!₂[0, 0], !₂[0, b], !₂[a, 0], !₂[a, b]} = a + b := by
  have add : ∀ V W : Finset Plane, V.Nonempty → W.Nonempty →
      meanWidth (V + W) = meanWidth V + meanWidth W := by
    intro V W hV hW
    have sum : ∀ θ, width (V + W) θ = width V θ + width W θ := by
      intro θ
      obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends hV θ
      obtain ⟨x', hx', y', hy', e', ends'⟩ := exists_ends hW θ
      rw [e, e', width_eq (add_mem_add hx hx') (add_mem_add hy hy')]
      · simp only [map_add]; ring
      · intro z hz
        obtain ⟨u, hu, u', hu', rfl⟩ := mem_add.mp hz
        simp only [map_add]
        exact ⟨add_le_add (ends u hu).1 (ends' u' hu').1, add_le_add (ends u hu).2 (ends' u' hu').2⟩
    simp only [meanWidth, sum]
    rw [intervalIntegral.integral_add ((continuous_width V).intervalIntegrable _ _)
      ((continuous_width W).intervalIntegrable _ _)]
    ring
  refine ⟨add, fun a b ha hb => ?_⟩
  have corners : ({!₂[0, 0], !₂[0, b], !₂[a, 0], !₂[a, b]} : Finset Plane) =
      {!₂[0, 0], !₂[a, 0]} + {!₂[0, 0], !₂[0, b]} := by
    have plus : ∀ s t u v : ℝ, (!₂[s, t] + !₂[u, v] : Plane) = !₂[s + u, t + v] := by
      intro s t u v; ext i; fin_cases i <;> simp
    ext p
    simp only [mem_add, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, plus,
      zero_add, add_zero, eq_comm (b := p)]
    tauto
  rw [corners, add _ _ ⟨!₂[0, 0], by simp⟩ ⟨!₂[0, 0], by simp⟩, meanWidth_pair, meanWidth_pair,
    EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [Real.dist_eq, ha, hb]

/-- Two shadows with a common point: the length of their union is at most the sum of the
two lengths. Two different single points show that a common point is needed. -/
theorem joining_sets :
    (∀ V W : Finset Plane, (V ∩ W).Nonempty → meanWidth (V ∪ W) ≤ meanWidth V + meanWidth W) ∧
      ∀ a b : Plane, a ≠ b → meanWidth {a} + meanWidth {b} < meanWidth ({a} ∪ {b}) := by
  constructor
  · rintro V W ⟨z, hz⟩
    obtain ⟨hzV, hzW⟩ := mem_inter.mp hz
    have join : ∀ θ, width (V ∪ W) θ ≤ width V θ + width W θ := by
      intro θ
      obtain ⟨x, hx, y, hy, e, -⟩ := exists_ends ⟨z, mem_union_left W hzV⟩ θ
      rw [e]
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · linarith [sub_le_width hx hy θ, sub_le_width hzW hzW θ]
      · linarith [sub_le_width hx hzV θ, sub_le_width hzW hy θ]
      · linarith [sub_le_width hx hzW θ, sub_le_width hzV hy θ]
      · linarith [sub_le_width hx hy θ, sub_le_width hzV hzV θ]
    have := integral_mono (continuous_width _) ((continuous_width V).add (continuous_width W)) join
    simp only [Pi.add_apply] at this
    rw [intervalIntegral.integral_add ((continuous_width V).intervalIntegrable _ _)
      ((continuous_width W).intervalIntegrable _ _)] at this
    simp only [integral_width] at this
    linarith
  · intro a b ne
    rw [meanWidth_singleton, meanWidth_singleton, singleton_union, meanWidth_pair, add_zero]
    exact dist_pos.mpr ne

/-! ### Section 2: half the perimeter -/

/-- Half the perimeter, for a convex polygon given by the list of its corners. -/
theorem meanWidth_polygon {n : ℕ} [NeZero n] (f : Fin n → Plane)
    (left : ∀ i j k, i < j → j < k → 0 < turn (f i) (f j) (f k)) :
    meanWidth (univ.image f) = (∑ i, dist (f i) (f (i + 1))) / 2 := by
  let v : ℕ → Plane := fun i => f (Fin.ofNat n i)
  have at_fin : ∀ i : Fin n, v i = f i := fun i => by simp [v]
  have hv : IsConvexCircuit v n := by
    refine ⟨Nat.pos_of_neZero n, by simp [v], fun i j k hij hjk hk => ?_⟩
    have := left ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ hij hjk
    simpa only [← at_fin] using this
  have corners : (range n).image v = univ.image f := by
    ext p
    simp only [mem_image, mem_range, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, by rw [← at_fin]; exact e⟩,
      fun ⟨i, e⟩ => ⟨i, i.2, by rw [at_fin]; exact e⟩⟩
  rw [← corners, meanWidth_eq_half_perimeter hv, ← Fin.sum_univ_eq_sum_range
    (fun i => dist (v i) (v (i + 1)))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [at_fin]
  congr 1
  simp only [v]
  congr 1
  ext
  simp [Fin.val_add]

/-- The distance of two points given by coordinates. -/
theorem dist_coords (s t u v : ℝ) :
    dist (!₂[s, t] : Plane) !₂[u, v] = √((s - u) ^ 2 + (t - v) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_sq (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A triangle that is not flat. One of the two orders of its corners turns left. -/
theorem meanWidth_triangle {a b c : Plane} (h : turn a b c ≠ 0) :
    meanWidth {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  have ordered : ∀ {a b c : Plane}, 0 < turn a b c →
      meanWidth {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
    intro a b c left
    have := meanWidth_polygon ![a, b, c] (by
      intro i j k hij hjk
      obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp <;> omega
      exact left)
    have corners : univ.image ![a, b, c] = {a, b, c} := by
      ext p; simp [Fin.exists_fin_succ, eq_comm]
    rw [corners] at this
    rw [this, Fin.sum_univ_three]; rfl
  rcases h.lt_or_gt with h | h
  · rw [pair_comm b c, ordered (by simp only [turn] at h ⊢; linarith), dist_comm a c,
      dist_comm c b, dist_comm b a]
    ring
  · exact ordered h

open Classical in
/-- The triangle with sides `3`, `4` and `5` has mean width `6`. So any wires whose cuts all
have capacity at least `n` cost at least `6 n`. The path along the two shorter sides costs
`7 n`. -/
theorem right_triangle {a b c : Plane} (hab : dist a b = 3) (hbc : dist b c = 4)
    (hca : dist c a = 5) :
    meanWidth {a, b, c} = 6 ∧
      (∀ (ι : Type) (E : Finset ι) (p q : ι → Plane) (cap : ι → ℝ) (n : ℝ),
        (∀ e ∈ E, 0 ≤ cap e) →
        (∀ C : Set Plane, (∃ x ∈ ({a, b, c} : Finset Plane), x ∈ C) →
          (∃ y ∈ ({a, b, c} : Finset Plane), y ∉ C) →
          n ≤ ∑ e ∈ E with ¬(p e ∈ C ↔ q e ∈ C), cap e) →
        6 * n ≤ ∑ e ∈ E, cap e * dist (p e) (q e)) ∧
      ∀ n : ℝ, n * dist a b + n * dist b c = 7 * n := by
  have area : turn a b c ≠ 0 := by
    have h1 := dist_sq a b
    have h2 := dist_sq b c
    have h3 := dist_sq c a
    rw [hab] at h1; rw [hbc] at h2; rw [hca] at h3
    have dot : (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) = 9 := by linarith
    have lagrange : turn a b c ^ 2 + ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) ^ 2 =
        ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * ((c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2) := by
      rw [turn]; ring
    rw [dot, ← h1, ← h3] at lagrange
    intro zero
    rw [zero] at lagrange
    norm_num at lagrange
  have six : meanWidth {a, b, c} = 6 := by
    rw [meanWidth_triangle area, hab, hbc, hca]; norm_num
  refine ⟨six, fun ι E p q cap n hcap cut => ?_, fun n => by rw [hab, hbc]; ring⟩
  rw [← six]
  exact meanWidth_mul_le_cost ⟨a, by simp⟩ E p q cap hcap n cut

/-- The regular hexagon with center at the origin and sides of length `s`. Its corners lie on
the circle of radius `s`, whose mean width is `π s`. The mean width of the hexagon is `3 s`,
and each of its shadows is at most `2 s` long. -/
theorem hexagon {s : ℝ} (hs : 0 < s) :
    let f : Fin 6 → Plane := ![!₂[s, 0], !₂[s / 2, √3 / 2 * s], !₂[-s / 2, √3 / 2 * s],
      !₂[-s, 0], !₂[-s / 2, -(√3 / 2 * s)], !₂[s / 2, -(√3 / 2 * s)]]
    (∀ i, dist (f i) (f (i + 1)) = s) ∧ (∀ i, dist (f i) 0 = s) ∧
      meanWidth (univ.image f) = 3 * s ∧ (∀ θ, width (univ.image f) θ ≤ 2 * s) ∧
      3 * s < 2 * Real.pi * s / 2 := by
  intro f
  have three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have root : ∀ x : ℝ, x = s ^ 2 → √x = s := fun x h => by rw [h, Real.sqrt_sq hs.le]
  have zero : (0 : Plane) = !₂[0, 0] := by ext i; fin_cases i <;> rfl
  have sides : ∀ i, dist (f i) (f (i + 1)) = s := by
    intro i
    fin_cases i <;> simp only [f] <;> refine (dist_coords _ _ _ _).trans (root _ ?_) <;>
      ring_nf <;> rw [three] <;> ring
  have radius : ∀ i, dist (f i) 0 = s := by
    intro i
    rw [zero]
    fin_cases i <;> refine (dist_coords _ _ _ _).trans (root _ ?_) <;> ring_nf <;>
      (try rw [three]) <;> ring
  have half := meanWidth_polygon f (by
    have pos : 0 < √3 * s ^ 2 := by positivity
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    all_goals fin_cases k <;> first | exact absurd hjk (by decide) | skip
    all_goals simp [f, turn]; nlinarith)
  refine ⟨sides, radius, ?_, fun θ => ?_, ?_⟩
  · rw [half]
    simp only [sides, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · obtain ⟨x, hx, y, hy, e, -⟩ := exists_ends ⟨f 0, mem_image_of_mem f (mem_univ 0)⟩ θ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have hi := abs_coord_le θ (f i)
    have hj := abs_coord_le θ (f j)
    rw [← dist_zero_right, radius] at hi hj
    rw [e]
    linarith [le_abs_self (coord θ (f i)), neg_abs_le (coord θ (f j))]
  · nlinarith [Real.pi_gt_three]

/-- The tour with a dent. Its last corner lies inside the rectangle of the others, so the mean
width is that of the rectangle, and half the length is larger. -/
theorem dent :
    let v : ℕ → Plane := fun i =>
      ![!₂[0, 0], !₂[4, 0], !₂[4, 3], !₂[0, 3], !₂[2, 1]] (Fin.ofNat 5 i)
    ∑ i ∈ range 5, dist (v i) (v (i + 1)) = 11 + 2 * √2 + √5 ∧ 16 < 11 + 2 * √2 + √5 ∧
      meanWidth {!₂[0, 0], !₂[4, 0], !₂[4, 3], !₂[0, 3], !₂[2, 1]} = 7 ∧
      ¬IsConvexCircuit v 5 := by
  intro v
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · have eight : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have nine : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have sixteen : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [sum_range_succ, range_zero, sum_empty, v, Fin.ofNat]
    norm_num [dist_coords, eight, nine, sixteen]
  · have h2 : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h5 : (2.23 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have box := meanWidth_rectangle (a := 4) (b := 3) (by norm_num) (by norm_num)
    rw [show (7 : ℝ) = 4 + 3 by norm_num, ← box]
    refine le_antisymm (meanWidth_le_of_subset_hull ⟨!₂[0, 0], by simp⟩ ?_)
      (meanWidth_mono ⟨!₂[0, 0], by simp⟩ ?_)
    · intro p hp
      by_cases old : p ∈ ({!₂[0, 0], !₂[4, 0], !₂[4, 3], !₂[0, 3]} : Finset Plane)
      · exact subset_convexHull ℝ _ old
      · -- `(2, 1)` is on the segment from `(2, 0)` to `(2, 3)`; both are on opposite sides.
        have : p = !₂[2, 1] := by simp at hp old; tauto
        subst this
        set H := convexHull ℝ ((({!₂[0, 0], !₂[4, 0], !₂[4, 3], !₂[0, 3]} : Finset Plane)) :
          Set Plane)
        have H1 : !₂[0, 0] ∈ H := subset_convexHull ℝ _ (by simp)
        have H2 : !₂[4, 0] ∈ H := subset_convexHull ℝ _ (by simp)
        have H3 : !₂[4, 3] ∈ H := subset_convexHull ℝ _ (by simp)
        have H4 : !₂[0, 3] ∈ H := subset_convexHull ℝ _ (by simp)
        have convex : Convex ℝ H := convex_convexHull ℝ _
        have low := convex H1 H2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        have top := convex H3 H4 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        have mid := convex low top (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num)
          (by norm_num)
        convert mid using 1
        ext i; fin_cases i <;> simp <;> norm_num
    · intro p; simp only [mem_insert, mem_singleton]; tauto
  · have := h.left_turn 0 3 4 (by norm_num) (by norm_num) (by norm_num)
    norm_num [v, turn, Fin.ofNat] at this

/-- Three points whose bracket is zero lie on a line. -/
theorem collinear_of_turn {a b c : Plane} (h : turn a b c = 0) : Collinear ℝ {a, b, c} := by
  by_cases same : a = b
  · subst same; simpa using collinear_pair ℝ a c
  have pos : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    have := dist_sq b a
    rw [← this]
    exact pow_ne_zero 2 (dist_ne_zero.mpr (Ne.symm same))
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) /
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
  rw [turn] at h
  ext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination (-(b 1 - a 1)) * h
  · linear_combination (b 0 - a 0) * h

/-- The mean width of three points is their largest distance exactly when they lie on a line. -/
theorem diameter_equality {a b c : Plane} {D : ℝ}
    (attained : ∃ x ∈ ({a, b, c} : Finset Plane), ∃ y ∈ ({a, b, c} : Finset Plane), dist x y = D)
    (largest : ∀ x ∈ ({a, b, c} : Finset Plane), ∀ y ∈ ({a, b, c} : Finset Plane), dist x y ≤ D) :
    meanWidth {a, b, c} = D ↔ Collinear ℝ {a, b, c} := by
  have lower := (diameter_bounds attained largest).1
  constructor
  · -- Off a line the two other distances add up to more than `D`.
    intro equal
    by_contra off
    rw [meanWidth_triangle fun h => off (collinear_of_turn h)] at equal
    have strict : ∀ x y z : Plane, ({x, y, z} : Set Plane) = {a, b, c} →
        dist x z < dist x y + dist y z := fun x y z e =>
      lt_of_le_of_ne (dist_triangle x y z) fun h =>
        off (e ▸ (dist_add_dist_eq_iff.mp h.symm).collinear)
    have h1 := strict a b c rfl
    have h2 := strict b c a (by ext; simp; tauto)
    have h3 := strict c a b (by ext; simp; tauto)
    have := dist_comm a b
    have := dist_comm b c
    have := dist_comm c a
    have := dist_nonneg (x := a) (y := b)
    have := dist_nonneg (x := b) (y := c)
    have := dist_nonneg (x := c) (y := a)
    obtain ⟨x, hx, y, hy, e⟩ := attained
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | (rw [dist_self] at e; linarith) | linarith
  · -- On a line the hull is the segment between two of the points.
    intro line
    have flat : ∀ x y z : Plane, Wbtw ℝ x y z → ({x, y, z} : Finset Plane) = {a, b, c} →
        meanWidth {a, b, c} = D := by
      intro x y z between e
      refine le_antisymm ?_ lower
      rw [← e]
      refine (meanWidth_le_of_subset_hull (W := {x, z}) ⟨x, by simp⟩ ?_).trans ?_
      · rw [coe_pair, convexHull_pair]
        intro p hp
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact mem_segment_iff_wbtw.mpr between
        · exact right_mem_segment ℝ _ _
      · rw [meanWidth_pair]
        exact largest x (e ▸ by simp) z (e ▸ by simp)
    rcases line.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact flat _ _ _ h rfl
    · exact flat _ _ _ h (by ext; simp; tauto)
    · exact flat _ _ _ h (by ext; simp; tauto)

/-- The two lines of the identity in the lemma `no_alternation`. -/
theorem bracket_identity (a b c d : Plane) :
    turn b c d • a + turn a b d • c = turn a c d • b + turn a b c • d ∧
      turn b c d + turn a b d = turn a c d + turn a b c := by
  constructor
  · ext i; fin_cases i <;> simp [turn] <;> ring
  · simp only [turn]; ring

/-- The brackets of the four points, both sides of the identity, and the point where the
diagonals meet. In every convex quadrilateral, dividing the identity by the sum of the
brackets gives a point inside both diagonals. -/
theorem diagonals_meet :
    (let a : Plane := !₂[0, 0]; let b : Plane := !₂[3, 0]
     let c : Plane := !₂[2, 2]; let d : Plane := !₂[0, 2]
     (turn b c d = 4 ∧ turn a b d = 6 ∧ turn a c d = 4 ∧ turn a b c = 6) ∧
      ((4 : ℝ) • a + (6 : ℝ) • c = !₂[12, 12] ∧ (4 : ℝ) • b + (6 : ℝ) • d = !₂[12, 12]) ∧
      !₂[6 / 5, 6 / 5] = (4 / 10 : ℝ) • a + (6 / 10 : ℝ) • c ∧
      !₂[6 / 5, 6 / 5] = (4 / 10 : ℝ) • b + (6 / 10 : ℝ) • d) ∧
    ∀ a b c d : Plane, 0 < turn a b c → 0 < turn a b d → 0 < turn a c d → 0 < turn b c d →
      (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩, fun a b c d abc abd acd bcd => ?_⟩
  · norm_num [turn]
  iterate 4 (ext i; fin_cases i <;> simp <;> norm_num)
  obtain ⟨points, sums⟩ := bracket_identity a b c d
  have pos : 0 < turn b c d + turn a b d := by linarith
  refine ⟨(turn b c d + turn a b d)⁻¹ • (turn b c d • a + turn a b d • c), ?_, ?_⟩
  · refine ⟨turn b c d / (turn b c d + turn a b d), turn a b d / (turn b c d + turn a b d),
      by positivity, by positivity, by field_simp, ?_⟩
    simp only [smul_add, smul_smul, div_eq_inv_mul]
  · rw [points, sums]
    rw [sums] at pos
    refine ⟨turn a c d / (turn a c d + turn a b c), turn a b c / (turn a c d + turn a b c),
      by positivity, by positivity, by field_simp, ?_⟩
    simp only [smul_add, smul_smul, div_eq_inv_mul]

/-- The corners of the unit square in a crossing order. The second coordinate goes up twice,
and its changes add up to `4`, not to twice its range. -/
theorem crossing_order :
    let v : ℕ → Plane := fun i => ![!₂[0, 0], !₂[1, 1], !₂[1, 0], !₂[0, 1]] (Fin.ofNat 4 i)
    let f : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
    (f (v 0) = 0 ∧ f (v 1) = 1 ∧ f (v 2) = 0 ∧ f (v 3) = 1 ∧ f (v 4) = 0) ∧
      ∑ i ∈ range 4, |f (v i) - f (v (i + 1))| = 4 ∧
      2 * extent ((range 4).image v) f = 2 ∧ turn (v 0) (v 1) (v 2) = -1 := by
  intro v f
  have values : f (v 0) = 0 ∧ f (v 1) = 1 ∧ f (v 2) = 0 ∧ f (v 3) = 1 ∧ f (v 4) = 0 := by
    simp [f, v, Fin.ofNat]
  obtain ⟨h0, h1, h2, h3, h4⟩ := values
  have range01 : ∀ p ∈ (range 4).image v, 0 ≤ f p ∧ f p ≤ 1 := by
    simp only [forall_mem_image, mem_range]
    intro i hi
    interval_cases i <;> simp [h0, h1, h2, h3]
  refine ⟨⟨h0, h1, h2, h3, h4⟩, ?_, ?_, by norm_num [v, turn, Fin.ofNat]⟩
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, h0, h1, h2, h3, h4]
    norm_num
  · rw [extent, high_eq (x := v 1) (mem_image_of_mem v (by simp)) fun p hp => by
        rw [h1]; exact (range01 p hp).2,
      low_eq (x := v 0) (mem_image_of_mem v (by simp)) fun p hp => by
        rw [h0]; exact (range01 p hp).1, h0, h1]
    norm_num

/-- The perimeter of a thin rhombus tends to twice the length of the segment between its far
corners. -/
theorem flat_rhombus :
    (∀ h : ℝ, dist (!₂[-1, 0] : Plane) !₂[0, -h] + dist (!₂[0, -h] : Plane) !₂[1, 0] +
      dist (!₂[1, 0] : Plane) !₂[0, h] + dist (!₂[0, h] : Plane) !₂[-1, 0] =
        4 * √(1 + h ^ 2)) ∧
      Filter.Tendsto (fun h : ℝ => 4 * √(1 + h ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * dist (!₂[-1, 0] : Plane) !₂[1, 0])) := by
  constructor
  · intro h
    simp only [dist_coords]
    ring_nf
  · have limit : (4 : ℝ) * √(1 + 0 ^ 2) = 2 * dist (!₂[-1, 0] : Plane) !₂[1, 0] := by
      rw [dist_coords, show ((-1 - 1) ^ 2 + (0 - 0) ^ 2 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [← limit]
    have : Continuous fun h : ℝ => 4 * √(1 + h ^ 2) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- If a segment were counted once, half the perimeter would be half its length. The mean width
is the whole length. -/
theorem flat_wrong {a b : Plane} (h : a ≠ b) :
    meanWidth {a, b} = dist a b ∧ meanWidth {a, b} ≠ dist a b / 2 := by
  have := dist_pos.mpr h
  rw [meanWidth_pair]
  exact ⟨rfl, by linarith⟩

/-- The two parts together. -/
theorem flat_polygons :
    ((∀ h : ℝ, dist (!₂[-1, 0] : Plane) !₂[0, -h] + dist (!₂[0, -h] : Plane) !₂[1, 0] +
      dist (!₂[1, 0] : Plane) !₂[0, h] + dist (!₂[0, h] : Plane) !₂[-1, 0] =
        4 * √(1 + h ^ 2)) ∧
      Filter.Tendsto (fun h : ℝ => 4 * √(1 + h ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * dist (!₂[-1, 0] : Plane) !₂[1, 0]))) ∧
      ∀ a b : Plane, a ≠ b → meanWidth {a, b} = dist a b ∧ meanWidth {a, b} ≠ dist a b / 2 :=
  ⟨flat_rhombus, fun _ _ => flat_wrong⟩

/-- The circuit `v` with the new corner `z` after the corner `v k`. -/
def insertCorner (v : ℕ → Plane) (k : ℕ) (z : Plane) (i : ℕ) : Plane :=
  if i ≤ k then v i else if i = k + 1 then z else v (i - 1)

/-- A new corner `z` between the neighbors `a` and `b` adds `(|a - z| + |z - b| - |a - b|) / 2`
to the mean width. Rules 3 and 5 for `{a, z, b}` allow at most this, so both are equalities. -/
theorem adding_a_corner {v : ℕ → Plane} {n k : ℕ} {z : Plane} (hv : IsConvexCircuit v n)
    (hk : k < n) (hw : IsConvexCircuit (insertCorner v k z) (n + 1)) :
    let V := (range n).image v
    let a := v k
    let b := v (k + 1)
    let growth := (dist a z + dist z b - dist a b) / 2
    meanWidth ((range (n + 1)).image (insertCorner v k z)) = meanWidth V + growth ∧
      meanWidth (V ∪ {a, z, b}) = meanWidth V + growth ∧
      meanWidth {a, z, b} - dist a b = growth := by
  intro V a b growth
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  have before : ∀ i ≤ k, insertCorner v k z i = v i := fun i hi => by simp [insertCorner, hi]
  have new : insertCorner v k z (k + 1) = z := by simp [insertCorner]
  have after : ∀ i, insertCorner v k z (k + 1 + 1 + i) = v (k + 1 + i) := fun i => by
    simp only [insertCorner]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega
  -- Only the edge from `a` to `b` changes.
  have sum : ∑ i ∈ range (k + 1 + m + 1), dist (insertCorner v k z i) (insertCorner v k z (i + 1)) =
      (∑ i ∈ range (k + 1 + m), dist (v i) (v (i + 1))) + (dist a z + dist z b - dist a b) := by
    have first : ∑ i ∈ range k, dist (insertCorner v k z i) (insertCorner v k z (i + 1)) =
        ∑ i ∈ range k, dist (v i) (v (i + 1)) := sum_congr rfl fun i hi => by
      have := mem_range.mp hi
      rw [before i (by omega), before (i + 1) (by omega)]
    have last : ∀ i, dist (insertCorner v k z (k + 1 + 1 + i))
        (insertCorner v k z (k + 1 + 1 + i + 1)) = dist (v (k + 1 + i)) (v (k + 1 + i + 1)) :=
      fun i => by rw [after i, add_assoc (k + 1 + 1) i 1, after (i + 1), ← add_assoc (k + 1) i 1]
    have third : insertCorner v k z (k + 1 + 1) = b := after 0
    rw [show k + 1 + m + 1 = k + 1 + 1 + m by omega, sum_range_add, sum_range_add _ (k + 1) m,
      sum_range_succ, sum_range_succ, sum_range_succ, first, before k le_rfl, new, third]
    simp only [last, a, b]
    ring
  -- The corners of the new circuit are those of `V` with `z`.
  have corners : (range (k + 1 + m + 1)).image (insertCorner v k z) = V ∪ {a, z, b} := by
    have next : b ∈ V := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact mem_image.mpr ⟨0, by simp, hv.closed.symm⟩
      · exact mem_image_of_mem v (mem_range.mpr (by omega))
    ext p
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_trichotomy i (k + 1) with h | rfl | h
      · exact Or.inl (mem_image.mpr ⟨i, mem_range.mpr (by omega), (before i (by omega)).symm⟩)
      · exact Or.inr (Or.inr (Or.inl new))
      · obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + 1 + j := ⟨i - (k + 1 + 1), by omega⟩
        exact Or.inl (mem_image.mpr ⟨k + 1 + j, mem_range.mpr (by omega), (after j).symm⟩)
    · have old : ∀ q ∈ V, ∃ i < k + 1 + m + 1, insertCorner v k z i = q := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
        have := mem_range.mp hi
        by_cases h : i ≤ k
        · exact ⟨i, by omega, before i h⟩
        · obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
          exact ⟨k + 1 + 1 + j, by omega, after j⟩
      rintro (h | rfl | rfl | rfl)
      · exact old p h
      · exact old _ (mem_image_of_mem v (mem_range.mpr (by omega)))
      · exact ⟨k + 1, by omega, new⟩
      · exact old _ next
  have grows : meanWidth ((range (k + 1 + m + 1)).image (insertCorner v k z)) =
      meanWidth V + growth := by
    rw [meanWidth_eq_half_perimeter hw, sum, meanWidth_eq_half_perimeter hv]
    simp only [growth]; ring
  refine ⟨grows, corners ▸ grows, ?_⟩
  -- Rule 3 bounds the growth from above, and rule 5 bounds that bound by the growth.
  have pair : ({a, b} : Finset Plane) ⊆ V ∩ {a, z, b} := by
    have next : b ∈ V := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact mem_image.mpr ⟨0, by simp, hv.closed.symm⟩
      · exact mem_image_of_mem v (mem_range.mpr (by omega))
    have here : a ∈ V := mem_image_of_mem v (mem_range.mpr (by omega))
    simp [insert_subset_iff, here, next]
  have rule3 := meanWidth_isLabelPrice.submod (V := V) (W := {a, z, b})
    ⟨a, pair (by simp)⟩
  have common := meanWidth_mono ⟨a, by simp⟩ pair
  have rule5 := price_le_half_path meanWidth_isLabelPrice (fun i => ![a, z, b] (Fin.ofNat 3 i)) 2
  have stops : (range (2 + 1)).image (fun i => ![a, z, b] (Fin.ofNat 3 i)) = {a, z, b} := by
    ext p
    simp only [mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [Fin.ofNat]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩]
  rw [stops] at rule5
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at rule5
  change _ ≤ (dist a z + dist z b + dist b a) / 2 at rule5
  rw [meanWidth_pair] at common
  rw [← corners, grows] at rule3
  rw [dist_comm b a] at rule5
  simp only [growth] at rule3 ⊢
  linarith

/-- The perimeter is the integral of the shadow lengths over half a turn. -/
theorem shadow_range {v : ℕ → Plane} {n : ℕ} (hv : IsConvexCircuit v n) {m M : ℝ}
    (bounds : ∀ θ, m ≤ width ((range n).image v) θ ∧ width ((range n).image v) θ ≤ M) :
    Real.pi * m ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) ∧
      ∑ i ∈ range n, dist (v i) (v (i + 1)) ≤ Real.pi * M := by
  have total : ∑ i ∈ range n, dist (v i) (v (i + 1)) =
      ∫ θ in (0 : ℝ)..Real.pi, width ((range n).image v) θ := by
    rw [integral_width, meanWidth_eq_half_perimeter hv]; ring
  have lower := integral_mono continuous_const (continuous_width _) fun θ => (bounds θ).1
  have upper := integral_mono (continuous_width _) continuous_const fun θ => (bounds θ).2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at lower upper
  rw [total]
  exact ⟨lower, upper⟩

open Classical in
/-- A relay at the center of the unit triangle. Every set of sites that separates the corners
cuts a wire. The cost `√3 n` lies between the bound `3 n / 2` and the cost `2 n` of the path. -/
theorem relay_star {a b c : Plane} (hab : dist a b = 1) (hbc : dist b c = 1) (hca : dist c a = 1)
    {n : ℝ} (hn : 0 < n) :
    let o : Plane := (1 / 3 : ℝ) • (a + b + c)
    let corner : Fin 3 → Plane := ![a, b, c]
    (∀ C : Set Plane, (∃ x ∈ ({a, b, c} : Finset Plane), x ∈ C) →
        (∃ y ∈ ({a, b, c} : Finset Plane), y ∉ C) →
        n ≤ ∑ e : Fin 3 with ¬(corner e ∈ C ↔ o ∈ C), n) ∧
      (∀ e, dist (corner e) o = 1 / √3) ∧ ∑ e, n * dist (corner e) o = √3 * n ∧
      √3 * n < 1.74 * n ∧ √3 * n < n * dist a b + n * dist b c ∧
      meanWidth {a, b, c} * n < √3 * n := by
  intro o corner
  have h1 := dist_sq a b
  have h2 := dist_sq b c
  have h3 := dist_sq c a
  rw [hab] at h1; rw [hbc] at h2; rw [hca] at h3
  have root : (0 : ℝ) < √3 := by positivity
  have square : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have third : ∀ x : Plane, dist x o ^ 2 = 1 / 3 → dist x o = 1 / √3 := by
    intro x h
    have : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, square]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp (h.trans this.symm)
  have lengths : ∀ e, dist (corner e) o = 1 / √3 := by
    intro e
    fin_cases e <;> refine third _ ?_ <;> rw [dist_sq] <;> simp [corner, o] <;> nlinarith
  have cost : ∑ e, n * dist (corner e) o = √3 * n := by
    simp only [lengths, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    rw [square]
  have upper : √3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have lower : 3 / 2 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨fun C hx hy => ?_, lengths, cost, by nlinarith, by rw [hab, hbc]; nlinarith, ?_⟩
  · -- A corner on the other side of the cut from the relay.
    obtain ⟨e, he⟩ : ∃ e, ¬(corner e ∈ C ↔ o ∈ C) := by
      by_contra! same
      obtain ⟨x, hx, xC⟩ := hx
      obtain ⟨y, hy, yC⟩ := hy
      have at_corner : ∀ p ∈ ({a, b, c} : Finset Plane), p ∈ C ↔ o ∈ C := by
        simp only [mem_insert, mem_singleton]
        rintro p (rfl | rfl | rfl)
        exacts [same 0, same 1, same 2]
      exact yC ((at_corner y hy).mpr ((at_corner x hx).mp xC))
    exact single_le_sum (f := fun _ : Fin 3 => n) (fun _ _ => hn.le)
      (mem_filter.mpr ⟨mem_univ e, he⟩)
  · rw [meanWidth_unit_triangle hab hbc hca]; nlinarith

/-- The positions of the lines in the direction `θ` that pass between `a` on one side and `b`
and `c` on the other. -/
def separating (a b c : Plane) (θ : ℝ) : Set ℝ :=
  {p | (coord θ a < p ∧ p < coord θ b ∧ p < coord θ c) ∨
    (coord θ b < p ∧ coord θ c < p ∧ p < coord θ a)}

/-- The length of the set of positions between one number and two others. -/
theorem volume_separating (a b c : Plane) (θ : ℝ) :
    volume.real (separating a b c θ) =
      max 0 (min (coord θ b) (coord θ c) - coord θ a) +
        max 0 (coord θ a - max (coord θ b) (coord θ c)) := by
  have split : separating a b c θ = Set.Ioo (coord θ a) (min (coord θ b) (coord θ c)) ∪
      Set.Ioo (max (coord θ b) (coord θ c)) (coord θ a) := by
    ext p; simp [separating, and_assoc]
  rw [split, measureReal_union _ measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
    measureReal_def, measureReal_def,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_comm 0,
    max_comm 0]
  rw [Set.disjoint_left]
  rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
  linarith

/-- A line that crosses the segment from `a` to `b` but misses `c` separates `a` or `b` from the
other two corners. -/
theorem crossing_splits (a b c : Plane) (θ : ℝ) :
    volume.real (separating a b c θ) + volume.real (separating b a c θ) = |coord θ (a - b)| := by
  rw [volume_separating, volume_separating, map_sub]
  rcases le_total (coord θ a) (coord θ b) with h1 | h1 <;>
    rcases le_total (coord θ a) (coord θ c) with h2 | h2 <;>
    rcases le_total (coord θ b) (coord θ c) with h3 | h3 <;>
    simp [h1, h2, h3, abs_of_nonneg, abs_of_nonpos]

theorem continuous_separating (a b c : Plane) :
    Continuous fun θ => volume.real (separating a b c θ) := by
  simp only [volume_separating]
  have := continuous_coord a
  have := continuous_coord b
  have := continuous_coord c
  fun_prop

/-- The lines that separate `a` from `b` and `c` have measure `|ab| + |ac| - |bc|`. The lines
through a corner are left out, and they have measure zero. -/
theorem separating_lines (a b c : Plane) :
    ∫ θ in (0 : ℝ)..Real.pi, volume.real (separating a b c θ) =
      dist a b + dist a c - dist b c := by
  have pair : ∀ x y z : Plane, (∫ θ in (0 : ℝ)..Real.pi, volume.real (separating x y z θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, volume.real (separating y x z θ) = 2 * dist x y := by
    intro x y z
    rw [← intervalIntegral.integral_add ((continuous_separating x y z).intervalIntegrable _ _)
      ((continuous_separating y x z).intervalIntegrable _ _)]
    simp only [crossing_splits, integral_abs_coord, dist_eq_norm]
  have swap : ∀ x y z θ, separating x y z θ = separating x z y θ := by
    intro x y z θ; ext p; simp only [separating, Set.mem_ofPred_eq]; tauto
  have h1 := pair a b c
  have h2 := pair a c b
  have h3 := pair b c a
  simp only [swap a c b] at h2
  simp only [swap b c a, swap c b a] at h3
  linarith

/-- The capacity that a single wire between the corners `x` and `y` sends across the cut around
the corner `z`. -/
def sent (n : ℝ) (x y z : Fin 3) : ℝ := if (x = z ↔ y = z) then 0 else n

/-- Three networks with one wire each. For each corner, the largest capacity across its cut is
`n`. But each network sends nothing across one of the cuts, and it costs only `n`. -/
theorem three_summands {corner : Fin 3 → Plane}
    (unit : ∀ x y, x ≠ y → dist (corner x) (corner y) = 1) {n : ℝ} (hn : 0 < n) :
    let x : Fin 3 → Fin 3 := ![0, 0, 1]
    let y : Fin 3 → Fin 3 := ![1, 2, 2]
    (∀ z, IsGreatest (Set.range fun r => sent n (x r) (y r) z) n) ∧
      (∀ r, ∃ z, sent n (x r) (y r) z = 0) ∧
      ∀ r, n * dist (corner (x r)) (corner (y r)) = n ∧ n < 3 / 2 * n := by
  intro x y
  refine ⟨fun z => ⟨?_, ?_⟩, fun r => ?_, fun r => ⟨?_, by linarith⟩⟩
  · fin_cases z
    exacts [⟨0, by simp [sent, x, y]⟩, ⟨0, by simp [sent, x, y]⟩, ⟨1, by simp [sent, x, y]⟩]
  · rintro _ ⟨r, rfl⟩
    simp only [sent]
    split_ifs <;> linarith
  · fin_cases r
    exacts [⟨2, by simp [sent, x, y]⟩, ⟨1, by simp [sent, x, y]⟩, ⟨0, by simp [sent, x, y]⟩]
  · rw [unit _ _ (by fin_cases r <;> simp [x, y]), mul_one]

/-- In one direction, the shadows of the two diagonals add up to at least the shadow of the
quadrilateral and at most twice as much. -/
theorem diagonal_shadows {v : ℕ → Plane} (hv : IsConvexCircuit v 4) (θ : ℝ) :
    width ((range 4).image v) θ ≤ |coord θ (v 0 - v 2)| + |coord θ (v 1 - v 3)| ∧
      |coord θ (v 0 - v 2)| + |coord θ (v 1 - v 3)| ≤ 2 * width ((range 4).image v) θ := by
  have mem : ∀ i < 4, v i ∈ (range 4).image v := fun i hi =>
    mem_image_of_mem v (mem_range.mpr hi)
  have changes := steps_eq_two_extent hv (coord θ)
  change _ = 2 * width ((range 4).image v) θ at changes
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, hv.closed] at changes
  simp only [map_sub]
  obtain ⟨x, hx, y, hy, e, ends⟩ := exists_ends ⟨v 0, mem 0 (by norm_num)⟩ θ
  constructor
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rw [e] at changes ⊢
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have a02 := abs_le.mp (le_refl |coord θ (v 0) - coord θ (v 2)|)
    have a13 := abs_le.mp (le_refl |coord θ (v 1) - coord θ (v 3)|)
    have a01 := abs_le.mp (le_refl |coord θ (v 0) - coord θ (v 1)|)
    have a12 := abs_le.mp (le_refl |coord θ (v 1) - coord θ (v 2)|)
    have a23 := abs_le.mp (le_refl |coord θ (v 2) - coord θ (v 3)|)
    have a30 := abs_le.mp (le_refl |coord θ (v 3) - coord θ (v 0)|)
    -- Opposite corners give one diagonal. Neighboring corners use the four changes.
    interval_cases i <;> interval_cases j <;>
      linarith [a02.1, a02.2, a13.1, a13.2, a01.1, a01.2, a12.1, a12.2, a23.1, a23.2, a30.1, a30.2]
  · have one : ∀ i < 4, ∀ j < 4, |coord θ (v i) - coord θ (v j)| ≤ width ((range 4).image v) θ :=
      fun i hi j hj => abs_le.mpr ⟨by linarith [sub_le_width (mem j hj) (mem i hi) θ],
        sub_le_width (mem i hi) (mem j hj) θ⟩
    linarith [one 0 (by norm_num) 2 (by norm_num), one 1 (by norm_num) 3 (by norm_num)]

/-- The two diagonals of a convex quadrilateral add up to at least half its perimeter and at
most its perimeter. -/
theorem two_diagonals {v : ℕ → Plane} (hv : IsConvexCircuit v 4) :
    (∑ i ∈ range 4, dist (v i) (v (i + 1))) / 2 ≤ dist (v 0) (v 2) + dist (v 1) (v 3) ∧
      dist (v 0) (v 2) + dist (v 1) (v 3) ≤ ∑ i ∈ range 4, dist (v i) (v (i + 1)) := by
  have segment : ∀ x : Plane, Continuous fun θ => |coord θ x| := fun x => (continuous_coord x).abs
  have lower := integral_mono (continuous_width _) ((segment _).add (segment _))
    fun θ => (diagonal_shadows hv θ).1
  have upper := integral_mono ((segment _).add (segment _))
    ((continuous_const (y := (2 : ℝ))).mul (continuous_width _))
    fun θ => (diagonal_shadows hv θ).2
  simp only [Pi.add_apply, Pi.mul_apply] at lower upper
  rw [intervalIntegral.integral_const_mul] at upper
  rw [intervalIntegral.integral_add ((segment _).intervalIntegrable _ _)
    ((segment _).intervalIntegrable _ _), integral_abs_coord, integral_abs_coord, integral_width,
    meanWidth_eq_half_perimeter hv, ← dist_eq_norm, ← dist_eq_norm] at lower upper
  constructor <;> linarith

end ATG.Exercises.MeanWidth
