import ATG.Geometry.MeanWidth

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

end ATG.Exercises.MeanWidth
