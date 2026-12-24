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
and each of its shadows is at most `2 s` long. Integrating gives `W ≤ π s` without the exact
value. -/
theorem hexagon {s : ℝ} (hs : 0 < s) :
    let f : Fin 6 → Plane := ![!₂[s, 0], !₂[s / 2, √3 / 2 * s], !₂[-s / 2, √3 / 2 * s],
      !₂[-s, 0], !₂[-s / 2, -(√3 / 2 * s)], !₂[s / 2, -(√3 / 2 * s)]]
    (∀ i, dist (f i) (f (i + 1)) = s) ∧ (∀ i, dist (f i) 0 = s) ∧
      meanWidth (univ.image f) = 3 * s ∧ (∀ θ, width (univ.image f) θ ≤ 2 * s) ∧
      meanWidth (univ.image f) ≤ Real.pi * s ∧ 3 * s < 2 * Real.pi * s / 2 := by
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
  have bound : ∀ θ, width (univ.image f) θ ≤ 2 * s := by
    intro θ
    obtain ⟨x, hx, y, hy, e, -⟩ := exists_ends ⟨f 0, mem_image_of_mem f (mem_univ 0)⟩ θ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have hi := abs_coord_le θ (f i)
    have hj := abs_coord_le θ (f j)
    rw [← dist_zero_right, radius] at hi hj
    rw [e]
    linarith [le_abs_self (coord θ (f i)), neg_abs_le (coord θ (f j))]
  refine ⟨sides, radius, ?_, bound, ?_, by nlinarith [Real.pi_gt_three]⟩
  · rw [half]
    simp only [sides, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · have := integral_mono (continuous_width (univ.image f)) continuous_const bound
    rw [integral_width, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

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

/-! ### Section 3: random lines and short wires -/

/-- The lines that meet a `2 × 3` rectangle have measure `10`, its perimeter. Those that meet a
segment of length `3` have measure `6`. -/
theorem lines_meet_rectangle :
    linesMeeting (convexHull ℝ
      (({!₂[0, 0], !₂[2, 0], !₂[2, 3], !₂[0, 3]} : Finset Plane) : Set Plane)) = 10 ∧
      ∀ a b : Plane, dist a b = 3 → linesMeeting (segment ℝ a b) = 6 := by
  constructor
  · rw [linesMeeting_hull ⟨!₂[0, 0], by simp⟩, meanWidth_rectangle (by norm_num) (by norm_num)]
    norm_num
  · intro a b h
    rw [linesMeeting_segment, h]; norm_num

/-- The share of the lines meeting the unit square that also meet a given diagonal. -/
theorem diagonal_chance :
    let square := convexHull ℝ
      (({!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} : Finset Plane) : Set Plane)
    linesMeetingBoth square (segment ℝ !₂[0, 0] !₂[1, 1]) / linesMeeting square = √2 / 2 := by
  intro square
  have inside : segment ℝ (!₂[0, 0] : Plane) !₂[1, 1] ⊆ square :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
  rw [linesMeetingBoth_of_subset inside, linesMeeting_segment, dist_coords,
    linesMeeting_hull ⟨!₂[0, 0], by simp⟩, meanWidth_rectangle one_pos one_pos]
  norm_num
  ring

/-- The box and the mean width of the three pins, with both inequalities between them. -/
theorem box_three_pins :
    let V : Finset Plane := {!₂[0, 0], !₂[4, 1], !₂[1, 3]}
    boxHalfPerimeter V = 7 ∧ meanWidth V = (√17 + √13 + √10) / 2 ∧
      |(√17 + √13 + √10) / 2 - 5.45| < 0.01 ∧ meanWidth V < boxHalfPerimeter V ∧
      boxHalfPerimeter V < √2 * meanWidth V := by
  intro V
  have box : boxHalfPerimeter V = 7 := by
    rw [boxHalfPerimeter, width_eq (S := V) (x := !₂[4, 1]) (y := !₂[0, 0]) (by simp [V])
        (by simp [V]) (by simp [V, coord_apply]),
      width_eq (S := V) (x := !₂[1, 3]) (y := !₂[0, 0]) (by simp [V])
        (by simp [V]) (by simp [V, coord_apply])]
    simp [coord_apply]; norm_num
  have mean : meanWidth V = (√17 + √13 + √10) / 2 := by
    rw [meanWidth_triangle (by norm_num [turn])]
    simp only [dist_coords]
    norm_num
  have l17 : (4.12 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have l13 : (3.60 : ℝ) < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have l10 : (3.162 : ℝ) < √10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u17 : √17 < 4.124 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have u13 : √13 < 3.61 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have u10 : √10 < 3.163 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have l2 : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨box, mean, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [box, mean]; linarith
  · rw [box, mean]; nlinarith

/-- A wire, given as a path inside a square with sides `10`. The lines that meet the square cross
it `s / 20` times on average, where `s` is its length. If the average is `360 / 1000`, then the
length is `7.2`. -/
theorem estimate_length (v : ℕ → Plane) (n : ℕ) :
    let square := convexHull ℝ
      (({!₂[0, 0], !₂[10, 0], !₂[10, 10], !₂[0, 10]} : Finset Plane) : Set Plane)
    let average := (∑ i ∈ range n, linesMeetingBoth square (segment ℝ (v i) (v (i + 1)))) /
      linesMeeting square
    let s := ∑ i ∈ range n, dist (v i) (v (i + 1))
    (∀ i ≤ n, v i ∈ square) →
      average = 2 * s / 40 ∧ (average = 360 / 1000 → s = 7.2) := by
  intro square average s inside
  have total : average = 2 * s / 40 := by
    have crossings : ∑ i ∈ range n, linesMeetingBoth square (segment ℝ (v i) (v (i + 1))) =
        2 * s := by
      rw [← crossings_path]
      refine sum_congr rfl fun i hi => linesMeetingBoth_of_subset ?_
      have := mem_range.mp hi
      exact (convex_convexHull ℝ _).segment_subset (inside i (by omega)) (inside (i + 1) (by omega))
    simp only [average, crossings, square]
    rw [linesMeeting_hull ⟨!₂[0, 0], by simp⟩, meanWidth_rectangle (by norm_num) (by norm_num)]
    norm_num
  refine ⟨total, fun h => ?_⟩
  rw [total] at h
  linarith

theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = √2 - 1 := by
  have pos : 0 < Real.tan (Real.pi / 8) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have small : Real.tan (Real.pi / 8) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have double := Real.tan_two_mul (x := Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four,
    eq_div_iff (by nlinarith)] at double
  have : √2 = Real.tan (Real.pi / 8) + 1 := by
    rw [show (2 : ℝ) = (Real.tan (Real.pi / 8) + 1) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  linarith

/-- For a uniform slope the share of the small angles is `√2 - 1`, and for a uniform direction it
is `1 / 2`. The measure on lines gives equal ranges of directions equal weight, here for the
lines that meet a disc. -/
theorem random_slope :
    volume.real {m : ℝ | m ∈ Set.Icc 0 1 ∧ Real.arctan m < Real.pi / 8} /
        volume.real (Set.Icc (0 : ℝ) 1) = √2 - 1 ∧
      volume.real {φ : ℝ | φ ∈ Set.Icc 0 (Real.pi / 4) ∧ φ < Real.pi / 8} /
        volume.real (Set.Icc 0 (Real.pi / 4)) = 1 / 2 ∧
      ∀ (a : Plane) (r α β : ℝ), 0 ≤ r →
        ∫ θ in α..β, volume.real (coord θ '' Metric.closedBall a r) = 2 * r * (β - α) := by
  have pi := Real.pi_pos
  refine ⟨?_, ?_, fun a r α β hr => ?_⟩
  · have two : 1 < √2 ∧ √2 < 2 :=
      ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
    have small : {m : ℝ | m ∈ Set.Icc 0 1 ∧ Real.arctan m < Real.pi / 8} = Set.Ico 0 (√2 - 1) := by
      ext m
      have key : Real.arctan m < Real.pi / 8 ↔ m < √2 - 1 := by
        rw [← tan_pi_div_eight, ← Real.arctan_lt_arctan_iff (y := Real.tan _),
          Real.arctan_tan (by linarith) (by linarith)]
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, key]
      constructor
      · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
    rw [small, Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Icc_of_le (by norm_num)]
    ring
  · have small : {φ : ℝ | φ ∈ Set.Icc 0 (Real.pi / 4) ∧ φ < Real.pi / 8} =
        Set.Ico 0 (Real.pi / 8) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
    rw [small, Real.volume_real_Ico_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
    rw [sub_zero, sub_zero, div_div_eq_mul_div, div_eq_iff (by positivity)]; ring
  · simp only [(disc_width a hr).1, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The unit triangle with one corner at the origin and one side at the angle `β`. -/
noncomputable def turnedTriangle (β : ℝ) : Finset Plane :=
  {!₂[0, 0], direction β, direction (Real.pi / 3 + β)}

/-- For `0 ≤ β ≤ π / 6` the box is `cos β` wide and `sin (π / 3 + β)` high. The ratio of the box to
the mean width is `(2 + √3) / 3` at first, and it is largest at `β = π / 12`. -/
theorem box_triangle :
    boxHalfPerimeter (turnedTriangle 0) / meanWidth (turnedTriangle 0) = (2 + √3) / 3 ∧
      (∀ β, 0 ≤ β → β ≤ Real.pi / 6 →
        boxHalfPerimeter (turnedTriangle β) / meanWidth (turnedTriangle β) =
          4 / 3 * Real.cos (Real.pi / 12) * Real.cos (β - Real.pi / 12)) ∧
      (∀ β, 0 ≤ β → β ≤ Real.pi / 6 →
        boxHalfPerimeter (turnedTriangle β) / meanWidth (turnedTriangle β) ≤
          4 / 3 * Real.cos (Real.pi / 12)) ∧
      boxHalfPerimeter (turnedTriangle (Real.pi / 12)) /
        meanWidth (turnedTriangle (Real.pi / 12)) = 4 / 3 * Real.cos (Real.pi / 12) := by
  have pi := Real.pi_pos
  have mean : ∀ β, meanWidth (turnedTriangle β) = 3 / 2 := by
    intro β
    have unit : ∀ φ, dist (!₂[0, 0] : Plane) (direction φ) = 1 := by
      intro φ
      rw [direction, dist_coords, show (0 - Real.cos φ) ^ 2 + (0 - Real.sin φ) ^ 2 = 1 by
        linarith [Real.sin_sq_add_cos_sq φ, neg_sq (Real.cos φ), neg_sq (Real.sin φ),
          zero_sub (Real.cos φ), zero_sub (Real.sin φ)], Real.sqrt_one]
    refine meanWidth_unit_triangle (unit _) ?_ (by rw [dist_comm]; exact unit _)
    have c := Real.cos_sub (Real.pi / 3 + β) β
    rw [show Real.pi / 3 + β - β = Real.pi / 3 by ring, Real.cos_pi_div_three] at c
    rw [direction, direction, dist_coords, show (Real.cos β - Real.cos (Real.pi / 3 + β)) ^ 2 +
      (Real.sin β - Real.sin (Real.pi / 3 + β)) ^ 2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq (Real.pi / 3 + β)],
      Real.sqrt_one]
  have box : ∀ β, 0 ≤ β → β ≤ Real.pi / 6 →
      boxHalfPerimeter (turnedTriangle β) = Real.cos β + Real.sin (Real.pi / 3 + β) := by
    intro β h0 h1
    have c1 : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have c2 : 0 ≤ Real.cos (Real.pi / 3 + β) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have c3 : Real.cos (Real.pi / 3 + β) ≤ Real.cos β :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
    have s1 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have s2 : Real.sin β ≤ Real.sin (Real.pi / 3 + β) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [boxHalfPerimeter, width_eq (x := direction β) (y := !₂[0, 0]) (by simp [turnedTriangle])
        (by simp [turnedTriangle])
        (by simp [turnedTriangle, coord_apply, direction, c1, c2, c3]),
      width_eq (x := direction (Real.pi / 3 + β)) (y := !₂[0, 0]) (by simp [turnedTriangle])
        (by simp [turnedTriangle]) (by
          simp [turnedTriangle, coord_apply, direction, s1, s2, s1.trans s2])]
    simp [coord_apply, direction]
  -- The sum of the two cosines as a product.
  have ratio : ∀ β, 0 ≤ β → β ≤ Real.pi / 6 →
      boxHalfPerimeter (turnedTriangle β) / meanWidth (turnedTriangle β) =
        4 / 3 * Real.cos (Real.pi / 12) * Real.cos (β - Real.pi / 12) := by
    intro β h0 h1
    have sine : Real.sin (Real.pi / 3 + β) = Real.cos (Real.pi / 6 - β) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have sum := Real.cos_add_cos β (Real.pi / 6 - β)
    rw [show (β + (Real.pi / 6 - β)) / 2 = Real.pi / 12 by ring,
      show (β - (Real.pi / 6 - β)) / 2 = β - Real.pi / 12 by ring] at sum
    rw [box β h0 h1, mean, sine, sum]; ring
  have positive : 0 ≤ Real.cos (Real.pi / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  refine ⟨?_, ratio, fun β h0 h1 => ?_, ?_⟩
  · rw [box 0 le_rfl (by linarith), mean, add_zero, Real.cos_zero, Real.sin_pi_div_three]; ring
  · rw [ratio β h0 h1]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  · rw [ratio _ (by linarith) (by linarith), sub_self, Real.cos_zero, mul_one]

/-! #### Counting crossings -/

/-- The shadow of a segment under a linear function. -/
theorem volume_segment (f : Plane →L[ℝ] ℝ) (a b : Plane) :
    volume (f '' segment ℝ a b) = ENNReal.ofReal |f a - f b| := by
  have : f '' segment ℝ a b = Set.uIcc (f a) (f b) := by
    rw [← segment_eq_uIcc]; exact image_segment ℝ f.toLinearMap.toAffineMap a b
  rw [this, Real.volume_interval, abs_sub_comm]

open Classical in
/-- If all but finitely many positions of an interval are covered twice by the shadows of some
segments, the shadows have at least twice the length of the interval. -/
theorem double_cover {ι : Type} (E : Finset ι) (P Q : ι → Plane) (f : Plane →L[ℝ] ℝ) {s t : ℝ}
    {N : Set ℝ} (hN : N.Finite)
    (twice : ∀ p ∈ Set.Icc s t, p ∉ N → 2 ≤ #{e ∈ E | p ∈ f '' segment ℝ (P e) (Q e)}) :
    2 * (t - s) ≤ ∑ e ∈ E, |f (P e) - f (Q e)| := by
  have closed : ∀ e, MeasurableSet (f '' segment ℝ (P e) (Q e)) := fun e => by
    have : f '' segment ℝ (P e) (Q e) = Set.uIcc (f (P e)) (f (Q e)) := by
      rw [← segment_eq_uIcc]; exact image_segment ℝ f.toLinearMap.toAffineMap _ _
    rw [this]; exact measurableSet_uIcc
  have count : 2 * volume (Set.Icc s t) ≤ ∑ e ∈ E, volume (f '' segment ℝ (P e) (Q e)) := by
    calc 2 * volume (Set.Icc s t) = ∫⁻ p, (Set.Icc s t).indicator (fun _ => 2) p := by
          rw [lintegral_indicator_const measurableSet_Icc]
      _ ≤ ∫⁻ p, ∑ e ∈ E, (f '' segment ℝ (P e) (Q e)).indicator 1 p := by
          apply lintegral_mono_ae
          filter_upwards [hN.measure_zero volume |> compl_mem_ae_iff.mpr] with p hp
          by_cases inside : p ∈ Set.Icc s t
          · have := twice p inside hp
            rw [Set.indicator_of_mem inside]
            simp only [Set.indicator_apply, Pi.one_apply, sum_boole]
            exact_mod_cast this
          · rw [Set.indicator_of_notMem inside]; exact zero_le
      _ = ∑ e ∈ E, volume (f '' segment ℝ (P e) (Q e)) := by
          rw [lintegral_finsetSum _ fun e _ => measurable_one.indicator (closed e)]
          exact sum_congr rfl fun e _ => lintegral_indicator_one (closed e)
  simp only [volume_segment, Real.volume_Icc] at count
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    show ∀ x : ENNReal, 2 * x = ENNReal.ofReal 2 * x from fun x => by simp,
    ← ENNReal.ofReal_mul (by norm_num)] at count
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun _ _ => abs_nonneg _)).mp count

/-- If a property holds at one of two times and fails at the other, it changes in between. -/
theorem exists_change (s : ℕ → Prop) {i j : ℕ} (hij : i ≤ j) (h : ¬(s i ↔ s j)) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬(s k ↔ s (k + 1)) := by
  by_contra! same
  refine h ?_
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have before : s i ↔ s j := by
      by_contra no
      exact no (ih no fun k h1 h2 => same k h1 (by omega))
    exact before.trans (same j hj (by omega))

open Classical in
/-- A line that meets the hull of a closed tour and contains no stop crosses at least two of its
steps, because the tour has to reach the other side and return. -/
theorem two_crossings (v : ℕ → Plane) {n : ℕ} (hn : 0 < n) (closed : v n = v 0)
    (f : Plane →L[ℝ] ℝ) {p : ℝ}
    (meets : p ∈ Set.Icc (low ((range n).image v) f) (high ((range n).image v) f))
    (misses : ∀ i < n, f (v i) ≠ p) :
    2 ≤ #{i ∈ range n | p ∈ f '' segment ℝ (v i) (v (i + 1))} := by
  have hne : ((range n).image v).Nonempty := ⟨v 0, mem_image_of_mem _ (mem_range.mpr hn)⟩
  obtain ⟨x, hx, ex⟩ := exists_high hne f
  obtain ⟨y, hy, ey⟩ := exists_low hne f
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  rw [mem_range] at hb ha
  have above : p < f (v b) := lt_of_le_of_ne (ex ▸ meets.2) (Ne.symm (misses b hb))
  have below : f (v a) < p := lt_of_le_of_ne (ey ▸ meets.1) (misses a ha)
  let s : ℕ → Prop := fun i => f (v i) < p
  have loop : s n ↔ s 0 := by simp only [s, closed]
  -- A step between the two sides crosses the line.
  have crosses : ∀ k, ¬(s k ↔ s (k + 1)) → p ∈ f '' segment ℝ (v k) (v (k + 1)) := by
    intro k hk
    have : f '' segment ℝ (v k) (v (k + 1)) = Set.uIcc (f (v k)) (f (v (k + 1))) := by
      rw [← segment_eq_uIcc]; exact image_segment ℝ f.toLinearMap.toAffineMap _ _
    rw [this, Set.mem_uIcc]
    simp only [s] at hk
    by_cases h : f (v k) < p
    · exact Or.inl ⟨h.le, not_lt.mp fun h' => hk ⟨fun _ => h', fun _ => h⟩⟩
    · refine Or.inr ⟨le_of_not_gt fun h' => hk ⟨fun h'' => absurd h'' h, fun h'' => ?_⟩,
        not_lt.mp h⟩
      exact absurd h'' (not_lt.mpr h'.le)
  have two : ∀ i j, i < j → j < n → ¬(s i ↔ s j) →
      2 ≤ #{i ∈ range n | p ∈ f '' segment ℝ (v i) (v (i + 1))} := by
    intro i j hij hj differ
    obtain ⟨k, k1, k2, hk⟩ := exists_change s hij.le differ
    obtain ⟨l, hl, hkl, hln⟩ : ∃ l, ¬(s l ↔ s (l + 1)) ∧ k ≠ l ∧ l < n := by
      by_cases back : s j ↔ s n
      · obtain ⟨l, -, l2, hl⟩ := exists_change s (Nat.zero_le i) (by tauto)
        exact ⟨l, hl, by omega, by omega⟩
      · obtain ⟨l, l1, l2, hl⟩ := exists_change s hj.le back
        exact ⟨l, hl, by omega, l2⟩
    refine (card_pair hkl).symm.trans_le (card_le_card ?_)
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_range]
    exact ⟨⟨by omega, crosses k hk⟩, hln, crosses l hl⟩
  have sa : s a := below
  have sb : ¬s b := not_lt.mpr above.le
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact two a b h hb (by tauto)
  · exact absurd sa sb
  · exact two b a h ha (by tauto)

open Classical in
/-- **The tour bound by counting lines.** Almost every line that meets the hull of the stops
crosses the tour at least twice. So twice the length of the tour, the measure of the lines
counted with their crossings, is at least twice the measure `2 W` of these lines. -/
theorem tour_by_lines (v : ℕ → Plane) {n : ℕ} (hn : 0 < n) (closed : v n = v 0) :
    (∀ θ, ∀ p ∈ coord θ '' convexHull ℝ (((range n).image v : Finset Plane) : Set Plane),
        (∀ i < n, coord θ (v i) ≠ p) →
        2 ≤ #{i ∈ range n | p ∈ coord θ '' segment ℝ (v i) (v (i + 1))}) ∧
      2 * (2 * meanWidth ((range n).image v)) ≤ 2 * ∑ i ∈ range n, dist (v i) (v (i + 1)) ∧
      2 * meanWidth ((range n).image v) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) := by
  have hne : ((range n).image v).Nonempty := ⟨v 0, mem_image_of_mem _ (mem_range.mpr hn)⟩
  have shadows : ∀ θ, 2 * width ((range n).image v) θ ≤
      ∑ i ∈ range n, |coord θ (v i) - coord θ (v (i + 1))| := by
    intro θ
    refine double_cover (range n) v (fun i => v (i + 1)) (coord θ)
      (N := ((range n).image fun i => coord θ (v i) : Finset ℝ)) (finite_toSet _) fun p hp hN => ?_
    refine two_crossings v hn closed (coord θ) hp fun i hi e => hN ?_
    exact mem_coe.mpr (mem_image.mpr ⟨i, mem_range.mpr hi, e⟩)
  have h := integral_mono (continuous_const.mul (continuous_width _))
    (continuous_finsetSum _ fun i _ => continuous_step (v i) (v (i + 1))) shadows
  simp only [Pi.mul_apply] at h
  rw [integral_steps, intervalIntegral.integral_const_mul, integral_width] at h
  refine ⟨fun θ p hp => ?_, h, by linarith⟩
  rw [coord_image_hull hne] at hp
  exact two_crossings v hn closed (coord θ) hp

/-- The average of the box over all rotations of the pins is `4 / π` times the mean width. -/
theorem turning_box {V : Finset Plane} (hV : V.Nonempty) :
    (∫ β in (0 : ℝ)..2 * Real.pi, boxHalfPerimeter (V.image (turned β))) / (2 * Real.pi) =
        4 / Real.pi * meanWidth V ∧
      1.27 < 4 / Real.pi ∧ 4 / Real.pi < 1.28 := by
  have pi := Real.pi_pos
  have cont := continuous_width V
  have round : ∀ c, ∫ β in (0 : ℝ)..2 * Real.pi, width V (c - β) = 2 * (2 * meanWidth V) := by
    intro c
    rw [intervalIntegral.integral_comp_sub_left (fun θ => width V θ) c, sub_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (b := c - 2 * Real.pi + Real.pi)
        (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)]
    have h1 := (width_periodic hV).intervalIntegral_add_eq (c - 2 * Real.pi) 0
    have h2 := (width_periodic hV).intervalIntegral_add_eq (c - 2 * Real.pi + Real.pi) 0
    rw [zero_add, integral_width] at h1 h2
    rw [show c - 2 * Real.pi + Real.pi + Real.pi = c by ring] at h2
    rw [h1, h2]; ring
  refine ⟨?_, ?_, ?_⟩
  · have shifted : ∀ c, Continuous fun β => width V (c - β) := fun c =>
      cont.comp (continuous_const.sub continuous_id)
    simp only [boxHalfPerimeter, width_turned hV]
    rw [intervalIntegral.integral_add ((shifted _).intervalIntegrable _ _)
      ((shifted _).intervalIntegrable _ _), round, round]
    field_simp; ring
  · rw [lt_div_iff₀ pi]; linarith [Real.pi_lt_d4]
  · rw [div_lt_iff₀ pi]; linarith [Real.pi_gt_d2]

/-! #### Wires on a chip -/

/-- Finitely many horizontal and vertical segments, from `P e` to `Q e`, connect the pins in `V`:
some connected part of their union contains all the pins. -/
structure Connects {ι : Type} (P Q : ι → Plane) (V : Finset Plane) : Prop where
  axis : ∀ e, P e 0 = Q e 0 ∨ P e 1 = Q e 1
  joined : ∃ C ⊆ ⋃ e, segment ℝ (P e) (Q e), IsPreconnected C ∧ (V : Set Plane) ⊆ C

/-- The length of a horizontal or vertical segment is the sum of its two shadows. -/
theorem dist_axis {a b : Plane} (h : a 0 = b 0 ∨ a 1 = b 1) :
    dist a b = |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rcases h with h | h <;> simp [h, Real.sqrt_sq_eq_abs]

/-- Every line between two pins meets a wire, so the shadows of the wires cover the shadow of the
pins. In the direction of the first axis, a vertical segment covers a single position. -/
theorem extent_le_wires {ι : Type} [Fintype ι] {P Q : ι → Plane} {V : Finset Plane}
    (hV : V.Nonempty) (h : Connects P Q V) (f : Plane →L[ℝ] ℝ) :
    extent V f ≤ ∑ e, |f (P e) - f (Q e)| := by
  obtain ⟨C, wires, conn, pins⟩ := h.joined
  obtain ⟨x, hx, ex⟩ := exists_high hV f
  obtain ⟨y, hy, ey⟩ := exists_low hV f
  have cover : Set.Icc (f y) (f x) ⊆ ⋃ e, f '' segment ℝ (P e) (Q e) := by
    refine ((conn.image f f.continuous.continuousOn).Icc_subset
      (Set.mem_image_of_mem f (pins hy)) (Set.mem_image_of_mem f (pins hx))).trans ?_
    rw [← Set.image_iUnion]
    exact Set.image_mono wires
  have bound := (measure_mono cover).trans (measure_iUnion_fintype_le volume _)
  simp only [volume_segment, Real.volume_Icc] at bound
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun _ _ => abs_nonneg _)] at bound
  rwa [extent, ex, ey]

theorem coord_zero (x : Plane) : coord 0 x = x 0 := by simp [coord_apply]

theorem coord_quarter (x : Plane) : coord (Real.pi / 2) x = x 1 := by simp [coord_apply]

/-- The total length of the wires is at least the half-perimeter of the box. -/
theorem chip_lower_bound {ι : Type} [Fintype ι] {P Q : ι → Plane} {V : Finset Plane}
    (hV : V.Nonempty) (h : Connects P Q V) :
    boxHalfPerimeter V ≤ ∑ e, dist (P e) (Q e) := by
  have across := extent_le_wires hV h (coord 0)
  have up := extent_le_wires hV h (coord (Real.pi / 2))
  simp only [coord_zero, coord_quarter] at across up
  simp only [fun e => dist_axis (h.axis e), sum_add_distrib]
  exact add_le_add across up

/-- The middle one of three numbers. -/
noncomputable def middle (x y z : ℝ) : ℝ := max (min x y) (min (max x y) z)

/-- The distances from the middle number add up to the largest minus the smallest. -/
theorem sum_middle (x y z : ℝ) :
    |x - middle x y z| + |y - middle x y z| + |z - middle x y z| =
      max x (max y z) - min x (min y z) := by
  unfold middle
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3 <;>
    simp [h1, h2, h3, abs_of_nonneg, abs_of_nonpos] <;> linarith

theorem width_triple (a b c : Plane) (θ : ℝ) :
    width {a, b, c} θ = max (coord θ a) (max (coord θ b) (coord θ c)) -
      min (coord θ a) (min (coord θ b) (coord θ c)) := by
  have hne : ({a, b, c} : Finset Plane).Nonempty := ⟨a, by simp⟩
  rw [width, extent, high, low, dite_eq_left hne, dite_eq_left hne]
  simp only [sup'_insert (insert_nonempty b {c}), inf'_insert (insert_nonempty b {c}),
    sup'_insert (singleton_nonempty c), inf'_insert (singleton_nonempty c),
    sup'_singleton, inf'_singleton]

theorem preconnected_segment (a b : Plane) : IsPreconnected (segment ℝ a b) :=
  (convex_segment a b).isPreconnected

/-- For three pins the half-perimeter of the box is enough: run each wire vertically to the middle
height and then horizontally to the middle point. -/
theorem chip_three_pins (a b c : Plane) :
    ∃ P Q : Fin 3 ⊕ Fin 3 → Plane, Connects P Q {a, b, c} ∧
      ∑ e, dist (P e) (Q e) = boxHalfPerimeter {a, b, c} := by
  let m := middle (a 0) (b 0) (c 0)
  let m' := middle (a 1) (b 1) (c 1)
  let pin : Fin 3 → Plane := ![a, b, c]
  let bend : Fin 3 → Plane := fun i => !₂[pin i 0, m']
  let P : Fin 3 ⊕ Fin 3 → Plane := Sum.elim pin bend
  let Q : Fin 3 ⊕ Fin 3 → Plane := Sum.elim bend fun _ => !₂[m, m']
  have axis : ∀ e, P e 0 = Q e 0 ∨ P e 1 = Q e 1 := by
    rintro (i | i)
    · left; simp [P, Q, bend]
    · right; simp [P, Q, bend]
  refine ⟨P, Q, ⟨axis, ⋃ i, segment ℝ (pin i) (bend i) ∪ segment ℝ (bend i) !₂[m, m'], ?_, ?_, ?_⟩,
    ?_⟩
  · refine Set.iUnion_subset fun i => Set.union_subset ?_ ?_
    · exact Set.subset_iUnion (fun e => segment ℝ (P e) (Q e)) (Sum.inl i)
    · exact Set.subset_iUnion (fun e => segment ℝ (P e) (Q e)) (Sum.inr i)
  · refine isPreconnected_iUnion
      ⟨!₂[m, m'], Set.mem_iInter.mpr fun i => Or.inr (right_mem_segment ℝ _ _)⟩ fun i => ?_
    exact IsPreconnected.union (bend i) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      (preconnected_segment _ _) (preconnected_segment _ _)
  · have reach : ∀ i, pin i ∈ ⋃ i, segment ℝ (pin i) (bend i) ∪ segment ℝ (bend i) !₂[m, m'] :=
      fun i => Set.mem_iUnion.mpr ⟨i, Or.inl (left_mem_segment ℝ _ _)⟩
    intro p hp
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    exacts [reach 0, reach 1, reach 2]
  · simp only [fun e => dist_axis (axis e)]
    rw [boxHalfPerimeter, width_triple, width_triple]
    simp only [coord_zero, coord_quarter, ← sum_middle]
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, P, Q, bend, pin, m, m']
    ring

/-- The two parts together. -/
theorem chip_wires :
    (∀ {ι : Type} [Fintype ι] {P Q : ι → Plane} {V : Finset Plane}, V.Nonempty →
      Connects P Q V → boxHalfPerimeter V ≤ ∑ e, dist (P e) (Q e)) ∧
      ∀ a b c : Plane, ∃ P Q : Fin 3 ⊕ Fin 3 → Plane, Connects P Q {a, b, c} ∧
        ∑ e, dist (P e) (Q e) = boxHalfPerimeter {a, b, c} :=
  ⟨chip_lower_bound, chip_three_pins⟩

/-- Suppose the wires have total shadow less than `2` on the axis `i`. Then some line between `0`
and `1`, outside a given finite set, meets the wires in at most one point. -/
theorem exists_single_crossing {ι : Type} [Fintype ι] {P Q : ι → Plane}
    (axis : ∀ e, P e 0 = Q e 0 ∨ P e 1 = Q e 1) (i : Fin 2) (short : ∑ e, |P e i - Q e i| < 2)
    {N : Set ℝ} (hN : N.Finite) :
    ∃ p, 0 < p ∧ p < 1 ∧ p ∉ N ∧
      {x ∈ ⋃ e, segment ℝ (P e) (Q e) | x i = p}.Subsingleton := by
  classical
  by_contra! none
  -- Leave out `N`, the two ends, and the positions of the segments along the line.
  have key := double_cover univ P Q (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (s := 0) (t := 1)
    (N := N ∪ {0, 1} ∪ Set.range fun e => P e i)
    ((hN.union (Set.toFinite _)).union (Set.finite_range _)) fun p hp out => by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
        not_exists] at out
      obtain ⟨⟨pN, p0, p1⟩, ends⟩ := out
      have many := none p (lt_of_le_of_ne hp.1 (Ne.symm p0)) (lt_of_le_of_ne hp.2 p1) pN
      obtain ⟨x, ⟨hx, xp⟩, y, ⟨hy, yp⟩, ne⟩ := many
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨e', he'⟩ := Set.mem_iUnion.mp hy
      have different : e ≠ e' := by
        rintro rfl
        refine ne ?_
        obtain ⟨s, t, -, -, st, rfl⟩ := he
        obtain ⟨s', t', -, -, st', rfl⟩ := he'
        have across : P e i ≠ Q e i := by
          intro same
          refine ends e ?_
          rw [← xp]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← same, ← add_mul, st, one_mul]
        ext j
        by_cases hj : j = i
        · subst hj; rw [xp, yp]
        · have other : P e j = Q e j := by
            rcases axis e with h | h <;> fin_cases i <;> fin_cases j <;>
              first | exact h | exact absurd h across | exact absurd rfl hj
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← other, ← add_mul, st, st']
      refine (card_pair different).symm.trans_le (card_le_card ?_)
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨⟨x, he, xp⟩, ⟨y, he', yp⟩⟩
  change 2 * (1 - 0) ≤ ∑ e, |P e i - Q e i| at key
  linarith

/-- **Four pins at the corners of the unit square** need wires of total length `3`, and `3` is
enough. -/
theorem chip_four_pins :
    let V : Finset Plane := {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]}
    boxHalfPerimeter V = 2 ∧
      (∀ {ι : Type} [Fintype ι] {P Q : ι → Plane}, Connects P Q V → 3 ≤ ∑ e, dist (P e) (Q e)) ∧
      ∃ P Q : Fin 3 → Plane, Connects P Q V ∧ ∑ e, dist (P e) (Q e) = 3 := by
  intro V
  have across : width V 0 = 1 := by
    rw [width_eq (S := V) (x := !₂[1, 0]) (y := !₂[0, 0]) (by simp [V]) (by simp [V])
      (by simp [V, coord_apply])]
    simp [coord_apply]
  have up : width V (Real.pi / 2) = 1 := by
    rw [width_eq (S := V) (x := !₂[0, 1]) (y := !₂[0, 0]) (by simp [V]) (by simp [V])
      (by simp [V, coord_apply])]
    simp [coord_apply]
  refine ⟨by rw [boxHalfPerimeter, across, up]; norm_num, ?_, ?_⟩
  · intro ι _ P Q h
    have hne : V.Nonempty := ⟨!₂[0, 0], by simp [V]⟩
    have h0 := extent_le_wires hne h (coord 0)
    have h1 := extent_le_wires hne h (coord (Real.pi / 2))
    change width V 0 ≤ _ at h0
    change width V (Real.pi / 2) ≤ _ at h1
    simp only [across, up, coord_zero, coord_quarter] at h0 h1
    simp only [fun e => dist_axis (h.axis e), sum_add_distrib]
    by_contra! short
    -- Both totals are less than `2`. Take a horizontal line at height `r` and a vertical line at
    -- `p`, each meeting the wires at most once, and not at their common point.
    obtain ⟨r, r0, r1, -, single⟩ := exists_single_crossing h.axis 1 (by linarith) Set.finite_empty
    obtain ⟨p, p0, p1, away, single'⟩ := exists_single_crossing h.axis 0 (by linarith)
      (single.finite.image fun x => x 0)
    obtain ⟨C, wires, conn, pins⟩ := h.joined
    have center : ∀ x ∈ C, x 0 = p → x 1 ≠ r := fun x hx e e' =>
      away ⟨x, ⟨wires hx, e'⟩, e⟩
    have vertical : (∀ x ∈ C, x 0 = p → r < x 1) ∨ ∀ x ∈ C, x 0 = p → x 1 < r := by
      by_contra! both
      obtain ⟨⟨x, hx, xp, xr⟩, y, hy, yp, yr⟩ := both
      have := single' ⟨wires hx, xp⟩ ⟨wires hy, yp⟩
      subst this
      exact center x hx xp (le_antisymm xr yr)
    have horizontal : (∀ x ∈ C, x 1 = r → p < x 0) ∨ ∀ x ∈ C, x 1 = r → x 0 < p := by
      by_contra! both
      obtain ⟨⟨x, hx, xr, xp⟩, y, hy, yr, yp⟩ := both
      have := single ⟨wires hx, xr⟩ ⟨wires hy, yr⟩
      subst this
      exact center x hx (le_antisymm xp yp) xr
    have c0 : Continuous fun x : Plane => x 0 := (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous
    have c1 : Continuous fun x : Plane => x 1 := (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous
    -- A quarter that no wire enters cannot hold a pin.
    have separate : ∀ A B : Set Plane, IsOpen A → IsOpen B → (∀ x ∈ C, x ∈ A ∨ x ∈ B) →
        (∀ x, x ∈ A → x ∉ B) → (∃ x ∈ V, x ∈ A) → (∃ y ∈ V, y ∈ B) → False := by
      rintro A B oA oB cover disjoint ⟨x, hx, xA⟩ ⟨y, hy, yB⟩
      obtain ⟨z, -, zA, zB⟩ := conn A B oA oB cover ⟨x, pins hx, xA⟩ ⟨y, pins hy, yB⟩
      exact disjoint z zA zB
    rcases vertical with ver | ver <;> rcases horizontal with hor | hor
    · -- The lower left quarter.
      refine separate ({x | x 0 < p} ∩ {x | x 1 < r}) ({x | p < x 0} ∪ {x | r < x 1})
        ((isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const))
        ((isOpen_lt continuous_const c0).union (isOpen_lt continuous_const c1)) ?_ ?_
        ⟨!₂[0, 0], by simp [V], by simp [p0, r0]⟩ ⟨!₂[1, 1], by simp [V], by simp [p1]⟩
      · intro x hx
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rcases lt_trichotomy (x 0) p with h | h | h
        · rcases lt_trichotomy (x 1) r with h' | h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inl (hor x hx h'))
          · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inr (ver x hx h))
        · exact Or.inr (Or.inl h)
      · intro x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rintro ⟨h, h'⟩ (h'' | h'')
        · exact lt_asymm h h''
        · exact lt_asymm h' h''
    · -- The lower right quarter.
      refine separate ({x | p < x 0} ∩ {x | x 1 < r}) ({x | x 0 < p} ∪ {x | r < x 1})
        ((isOpen_lt continuous_const c0).inter (isOpen_lt c1 continuous_const))
        ((isOpen_lt c0 continuous_const).union (isOpen_lt continuous_const c1)) ?_ ?_
        ⟨!₂[1, 0], by simp [V], by simp [p1, r0]⟩ ⟨!₂[0, 1], by simp [V], by simp [p0]⟩
      · intro x hx
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rcases lt_trichotomy (x 0) p with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (ver x hx h))
        · rcases lt_trichotomy (x 1) r with h' | h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inl (hor x hx h'))
          · exact Or.inr (Or.inr h')
      · intro x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rintro ⟨h, h'⟩ (h'' | h'')
        · exact lt_asymm h h''
        · exact lt_asymm h' h''
    · -- The upper left quarter.
      refine separate ({x | x 0 < p} ∩ {x | r < x 1}) ({x | p < x 0} ∪ {x | x 1 < r})
        ((isOpen_lt c0 continuous_const).inter (isOpen_lt continuous_const c1))
        ((isOpen_lt continuous_const c0).union (isOpen_lt c1 continuous_const)) ?_ ?_
        ⟨!₂[0, 1], by simp [V], by simp [p0, r1]⟩ ⟨!₂[1, 0], by simp [V], by simp [p1]⟩
      · intro x hx
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rcases lt_trichotomy (x 0) p with h | h | h
        · rcases lt_trichotomy (x 1) r with h' | h' | h'
          · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl (hor x hx h'))
          · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr (ver x hx h))
        · exact Or.inr (Or.inl h)
      · intro x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rintro ⟨h, h'⟩ (h'' | h'')
        · exact lt_asymm h h''
        · exact lt_asymm h' h''
    · -- The upper right quarter.
      refine separate ({x | p < x 0} ∩ {x | r < x 1}) ({x | x 0 < p} ∪ {x | x 1 < r})
        ((isOpen_lt continuous_const c0).inter (isOpen_lt continuous_const c1))
        ((isOpen_lt c0 continuous_const).union (isOpen_lt c1 continuous_const)) ?_ ?_
        ⟨!₂[1, 1], by simp [V], by simp [p1, r1]⟩ ⟨!₂[0, 0], by simp [V], by simp [p0]⟩
      · intro x hx
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rcases lt_trichotomy (x 0) p with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (ver x hx h))
        · rcases lt_trichotomy (x 1) r with h' | h' | h'
          · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl (hor x hx h'))
          · exact Or.inl ⟨h, h'⟩
      · intro x
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rintro ⟨h, h'⟩ (h'' | h'')
        · exact lt_asymm h h''
        · exact lt_asymm h' h''
  · -- Three sides of the square.
    let P : Fin 3 → Plane := ![!₂[0, 1], !₂[0, 0], !₂[1, 0]]
    let Q : Fin 3 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]
    have axis : ∀ e, P e 0 = Q e 0 ∨ P e 1 = Q e 1 := by
      intro e; fin_cases e <;> simp [P, Q]
    refine ⟨P, Q, ⟨axis, (segment ℝ (P 0) (Q 0) ∪ segment ℝ (P 1) (Q 1)) ∪ segment ℝ (P 2) (Q 2),
      ?_, ?_, ?_⟩, ?_⟩
    · have part := fun e => Set.subset_iUnion (fun e => segment ℝ (P e) (Q e)) e
      exact Set.union_subset (Set.union_subset (part 0) (part 1)) (part 2)
    · refine IsPreconnected.union (!₂[1, 0]) (Or.inr (right_mem_segment ℝ _ _))
        (left_mem_segment ℝ _ _) ?_ (preconnected_segment _ _)
      exact IsPreconnected.union (!₂[0, 0]) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (preconnected_segment _ _) (preconnected_segment _ _)
    · intro x hx
      simp only [V, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (right_mem_segment ℝ _ _))
      · exact Or.inl (Or.inr (right_mem_segment ℝ _ _))
      · exact Or.inr (right_mem_segment ℝ _ _)
      · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
    · simp only [fun e => dist_axis (axis e), Fin.sum_univ_three]
      simp [P, Q]; norm_num

end ATG.Exercises.MeanWidth
