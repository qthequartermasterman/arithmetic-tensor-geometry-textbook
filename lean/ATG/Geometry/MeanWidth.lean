import ATG.Geometry.PlanarPrice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Mean width is half the perimeter

Look at a finite set of points in the plane from a direction and measure its shadow.
The mean width is the average shadow, scaled so that a segment has its length.

1. The shadow of a segment integrates to twice its length (`integral_abs_coord`).
2. Around a closed tour, the shadows of the steps add up to at least twice the
   shadow of the corners (`two_extent_le_steps`).
3. Around a convex circuit a linear function rises once and falls once, so they add
   up to exactly twice the shadow (`steps_eq_two_extent`).
4. Integrate over all directions (`meanWidth_eq_half_perimeter`).

A segment counts twice in the perimeter: its circuit goes there and back.

The pinned OpenAI library proves the formula for three points, by integrating the same
identity against Gaussian directions
(`OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle`). The proof here uses angles and
covers every convex polygon. `ATG.Geometry.GaussianWidth` compares the two averages.
-/

open Finset MeasureTheory

namespace ATG.Geometry.MeanWidth

open PlanarPrice

/-! ### Shadows -/

/-- The position of the shadow of a point in the direction `(cos θ, sin θ)`. -/
noncomputable def coord (θ : ℝ) : Plane →L[ℝ] ℝ :=
  Real.cos θ • EuclideanSpace.proj 0 + Real.sin θ • EuclideanSpace.proj 1

theorem coord_apply (θ : ℝ) (x : Plane) : coord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  simp [coord]

/-- The largest value of `f` on `S`. It is zero for the empty set. -/
noncomputable def high (S : Finset Plane) (f : Plane →L[ℝ] ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h f else 0

/-- The smallest value of `f` on `S`. It is zero for the empty set. -/
noncomputable def low (S : Finset Plane) (f : Plane →L[ℝ] ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h f else 0

/-- The range of `f` on `S`. -/
noncomputable def extent (S : Finset Plane) (f : Plane →L[ℝ] ℝ) : ℝ := high S f - low S f

/-- The length of the shadow of `S` in the direction `θ`. -/
noncomputable def width (S : Finset Plane) (θ : ℝ) : ℝ := extent S (coord θ)

/-- Half the integral of the shadow over half a turn. -/
noncomputable def meanWidth (S : Finset Plane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, width S θ) / 2

section Shadow

variable {S T : Finset Plane} {f : Plane →L[ℝ] ℝ}

theorem le_high {x : Plane} (hx : x ∈ S) : f x ≤ high S f := by
  rw [high, dite_eq_left ⟨x, hx⟩]; exact le_sup' f hx

theorem low_le {x : Plane} (hx : x ∈ S) : low S f ≤ f x := by
  rw [low, dite_eq_left ⟨x, hx⟩]; exact inf'_le f hx

theorem exists_high (hS : S.Nonempty) (f : Plane →L[ℝ] ℝ) : ∃ x ∈ S, high S f = f x := by
  rw [high, dite_eq_left hS]; exact exists_mem_eq_sup' hS _

theorem exists_low (hS : S.Nonempty) (f : Plane →L[ℝ] ℝ) : ∃ x ∈ S, low S f = f x := by
  rw [low, dite_eq_left hS]; exact exists_mem_eq_inf' hS _

theorem continuous_coord (x : Plane) : Continuous fun θ => coord θ x := by
  simp only [coord_apply]; fun_prop

theorem continuous_high (S : Finset Plane) : Continuous fun θ => high S (coord θ) := by
  by_cases h : S.Nonempty
  · have : (fun θ => high S (coord θ)) = fun θ => S.sup' h fun x => coord θ x := by
      funext θ; rw [high, dite_eq_left h]
    rw [this]
    exact Continuous.finset_sup'_apply h fun x _ => continuous_coord x
  · have : (fun θ => high S (coord θ)) = fun _ => 0 := by funext θ; rw [high, dite_eq_right h]
    rw [this]; exact continuous_const

theorem continuous_low (S : Finset Plane) : Continuous fun θ => low S (coord θ) := by
  by_cases h : S.Nonempty
  · have : (fun θ => low S (coord θ)) = fun θ => S.inf' h fun x => coord θ x := by
      funext θ; rw [low, dite_eq_left h]
    rw [this]
    exact Continuous.finset_inf'_apply h fun x _ => continuous_coord x
  · have : (fun θ => low S (coord θ)) = fun _ => 0 := by funext θ; rw [low, dite_eq_right h]
    rw [this]; exact continuous_const

theorem continuous_step (x y : Plane) : Continuous fun θ => |coord θ x - coord θ y| :=
  ((continuous_coord x).sub (continuous_coord y)).abs

theorem continuous_width (S : Finset Plane) : Continuous (width S) :=
  (continuous_high S).sub (continuous_low S)

/-- A larger set has a larger shadow. -/
theorem width_mono (hS : S.Nonempty) (h : S ⊆ T) (θ : ℝ) : width S θ ≤ width T θ := by
  obtain ⟨x, hx, ex⟩ := exists_high hS (coord θ)
  obtain ⟨y, hy, ey⟩ := exists_low hS (coord θ)
  have := le_high (f := coord θ) (h hx)
  have := low_le (f := coord θ) (h hy)
  simp only [width, extent]; linarith

/-- The shadow of the convex hull is no larger than the shadow of the points. -/
theorem mem_Icc_of_mem_hull {x : Plane} (hx : x ∈ convexHull ℝ (S : Set Plane)) :
    f x ∈ Set.Icc (low S f) (high S f) := by
  have : convexHull ℝ (S : Set Plane) ⊆ f ⁻¹' Set.Icc (low S f) (high S f) :=
    convexHull_min (fun y hy => ⟨low_le hy, le_high hy⟩)
      ((convex_Icc _ _).linear_preimage f.toLinearMap)
  exact this hx

end Shadow

/-! ### Segments -/

/-- The shadow of a segment, summed over half a turn, is twice its length. -/
theorem integral_abs_coord (x : Plane) : ∫ θ in (0 : ℝ)..Real.pi, |coord θ x| = 2 * ‖x‖ := by
  -- Write `x` in polar coordinates, so that its shadow is `r |cos (θ - α)|`.
  let z : ℂ := ⟨x 0, x 1⟩
  have norm_eq : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [z]
  have polar : ∀ θ, |coord θ x| = ‖x‖ * |Real.cos (θ - z.arg)| := by
    intro θ
    have h0 : x 0 = ‖x‖ * Real.cos z.arg := by rw [← norm_eq, Complex.norm_mul_cos_arg]
    have h1 : x 1 = ‖x‖ * Real.sin z.arg := by rw [← norm_eq, Complex.norm_mul_sin_arg]
    have pull : ‖x‖ * |Real.cos (θ - z.arg)| = |‖x‖ * Real.cos (θ - z.arg)| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
    rw [pull, coord_apply, Real.cos_sub]
    congr 1
    calc _ = Real.cos θ * (‖x‖ * Real.cos z.arg) + Real.sin θ * (‖x‖ * Real.sin z.arg) := by
          rw [← h0, ← h1]
      _ = _ := by ring
  have periodic : Function.Periodic (fun θ => |Real.cos θ|) Real.pi := fun θ => by
    simp [Real.cos_add_pi]
  have half : ∫ θ in (-(Real.pi / 2))..(-(Real.pi / 2) + Real.pi), |Real.cos θ| = 2 := by
    have e : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    rw [e]
    have : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
    rw [this, integral_cos]
    simp; norm_num
  simp only [polar]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|)]
  have shift := periodic.intervalIntegral_add_eq (0 - z.arg) (-(Real.pi / 2))
  have e : 0 - z.arg + Real.pi = Real.pi - z.arg := by ring
  rw [e] at shift
  rw [shift, half]; ring

/-- A single point has no width. -/
theorem meanWidth_singleton (a : Plane) : meanWidth {a} = 0 := by
  have : ∀ θ, width {a} θ = 0 := fun θ => by simp [width, extent, high, low]
  simp [meanWidth, this]

/-- The shadow of two points is the shadow of their difference. -/
theorem width_pair (a b : Plane) (θ : ℝ) : width {a, b} θ = |coord θ (a - b)| := by
  have hne : ({a, b} : Finset Plane).Nonempty := ⟨a, by simp⟩
  rw [width, extent, high, low, dite_eq_left hne, dite_eq_left hne, map_sub]
  simp only [sup'_insert (singleton_nonempty b), inf'_insert (singleton_nonempty b),
    sup'_singleton, inf'_singleton]
  exact max_sub_min_eq_abs' _ _

/-- A segment has its length as mean width. -/
theorem meanWidth_pair (a b : Plane) : meanWidth {a, b} = dist a b := by
  simp only [meanWidth, width_pair, integral_abs_coord, dist_eq_norm]; ring

/-- If one continuous function is below another in every direction, so are the integrals. -/
theorem integral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, f θ ≤ g θ) : ∫ θ in (0 : ℝ)..Real.pi, f θ ≤ ∫ θ in (0 : ℝ)..Real.pi, g θ :=
  intervalIntegral.integral_mono_on Real.pi_pos.le (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun θ _ => h θ

/-- A larger set has a larger mean width. -/
theorem meanWidth_mono {V W : Finset Plane} (hV : V.Nonempty) (h : V ⊆ W) :
    meanWidth V ≤ meanWidth W := by
  have := integral_mono (continuous_width V) (continuous_width W) (width_mono hV h)
  simp only [meanWidth]; linarith

/-! ### Closed tours and convex circuits -/

/-- Around a closed tour, the shadows of the steps add up to at least twice the
shadow of the points: the tour must get from the lowest to the highest and back. -/
theorem two_extent_le_steps (v : ℕ → Plane) {n : ℕ} (hn : 0 < n) (closed : v n = v 0)
    (L : Plane →L[ℝ] ℝ) :
    2 * extent ((range n).image v) L ≤ ∑ i ∈ range n, |L (v i) - L (v (i + 1))| := by
  have hne : ((range n).image v).Nonempty := ⟨v 0, mem_image_of_mem _ (mem_range.mpr hn)⟩
  set f := fun i => L (v i)
  have close : f n = f 0 := by simp only [f, closed]
  have walk : ∀ i j, i ≤ j → |f i - f j| ≤ ∑ k ∈ Ico i j, |f k - f (k + 1)| := by
    intro i j hij
    simpa only [Real.dist_eq] using dist_le_Ico_sum_dist f hij
  have key : ∀ i j, i ≤ j → j < n → 2 * |f i - f j| ≤ ∑ k ∈ range n, |f k - f (k + 1)| := by
    intro i j hij hj
    have split : ∑ k ∈ range n, |f k - f (k + 1)| = (∑ k ∈ Ico 0 i, |f k - f (k + 1)|) +
        (∑ k ∈ Ico i j, |f k - f (k + 1)|) + ∑ k ∈ Ico j n, |f k - f (k + 1)| := by
      rw [sum_Ico_consecutive _ (Nat.zero_le i) hij, sum_Ico_consecutive _ (Nat.zero_le j) hj.le,
        range_eq_Ico]
    have h1 := walk 0 i (Nat.zero_le i)
    have h2 := walk i j hij
    have h3 := walk j n hj.le
    rw [close] at h3
    have := abs_sub_le (f j) (f 0) (f i)
    rw [abs_sub_comm (f j) (f i)] at this
    linarith
  obtain ⟨x, hx, ex⟩ := exists_high hne L
  obtain ⟨y, hy, ey⟩ := exists_low hne L
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have bound : 2 * |f i - f j| ≤ ∑ k ∈ range n, |f k - f (k + 1)| := by
    rcases le_total i j with h | h
    · exact key i j h (mem_range.mp hj)
    · rw [abs_sub_comm]; exact key j i h (mem_range.mp hi)
  calc 2 * extent ((range n).image v) L = 2 * (f i - f j) := by rw [extent, ex, ey]
    _ ≤ 2 * |f i - f j| := by linarith [le_abs_self (f i - f j)]
    _ ≤ _ := bound

/-- `v 0, …, v (n - 1)` go once around a convex set counterclockwise: any three of them,
in order, turn left. For `n = 2` this asks nothing and the circuit goes along a segment
and back. For `n = 1` it is a point. -/
structure IsConvexCircuit (v : ℕ → Plane) (n : ℕ) : Prop where
  pos : 0 < n
  closed : v n = v 0
  left_turn : ∀ i j k, i < j → j < k → k < n → 0 < turn (v i) (v j) (v k)

theorem _root_.ATG.Geometry.PlanarPrice.IsConvexPolygon.isConvexCircuit {v : ℕ → Plane} {n : ℕ}
    (h : IsConvexPolygon v n) : IsConvexCircuit v n :=
  ⟨by have := h.three_le; omega, h.closed, h.left_turn⟩

/-- Around a convex circuit the shadows of the edges cover the shadow exactly twice. -/
theorem steps_eq_two_extent {v : ℕ → Plane} {n : ℕ} (hv : IsConvexCircuit v n) (L : Plane →L[ℝ] ℝ) :
    ∑ i ∈ range n, |L (v i) - L (v (i + 1))| = 2 * extent ((range n).image v) L := by
  apply le_antisymm _ (two_extent_le_steps v hv.pos hv.closed L)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hv.pos; omega⟩
  obtain ⟨a, ha, b, hb, -, var⟩ := variation_le v hv.left_turn L m (by omega)
  rw [← hv.closed, ← sum_range_succ (fun i => |L (v (i + 1)) - L (v i)|)] at var
  have top := le_high (f := L) (mem_image_of_mem v (mem_range.mpr (by omega : a < m + 1)))
  have bot := low_le (f := L) (mem_image_of_mem v (mem_range.mpr (by omega : b < m + 1)))
  simp only [extent, abs_sub_comm (L (v _)) (L (v (_ + 1)))]
  linarith

theorem integral_steps (v : ℕ → Plane) (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∑ i ∈ range n, |coord θ (v i) - coord θ (v (i + 1))| =
      2 * ∑ i ∈ range n, dist (v i) (v (i + 1)) := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_step (v i) (v (i + 1))).intervalIntegrable _ _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [← map_sub, integral_abs_coord, dist_eq_norm]

/-- A closed tour is at least twice as long as the mean width of its stops. -/
theorem meanWidth_stops_le_half_tour (v : ℕ → Plane) {n : ℕ} (hn : 0 < n) (closed : v n = v 0) :
    meanWidth ((range n).image v) ≤ (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 := by
  have h := integral_mono (continuous_const.mul (continuous_width _))
    (continuous_finsetSum _ fun i _ => continuous_step (v i) (v (i + 1)))
    fun θ => two_extent_le_steps v hn closed (coord θ)
  simp only [Pi.mul_apply] at h
  rw [integral_steps, intervalIntegral.integral_const_mul] at h
  rw [meanWidth]; linarith

/-- A closed tour that visits every point of `V`, and perhaps others, is at least twice as
long as the mean width of `V`. -/
theorem meanWidth_le_half_tour {V : Finset Plane} (hV : V.Nonempty) (v : ℕ → Plane) {n : ℕ}
    (hn : 0 < n) (closed : v n = v 0) (visits : V ⊆ (range n).image v) :
    meanWidth V ≤ (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 :=
  (meanWidth_mono hV visits).trans (meanWidth_stops_le_half_tour v hn closed)

/-- **Mean width is half the perimeter**, for convex polygons, segments counted twice,
and points. -/
theorem meanWidth_eq_half_perimeter {v : ℕ → Plane} {n : ℕ} (hv : IsConvexCircuit v n) :
    meanWidth ((range n).image v) = (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 := by
  have h := integral_steps v n
  simp only [steps_eq_two_extent hv, intervalIntegral.integral_const_mul] at h
  simp only [meanWidth, width]; linarith

/-- The unit triangle, with its corners listed counterclockwise. -/
theorem meanWidth_unit_triangle_of_left {a b c : Plane} (left : 0 < turn a b c) (hab : dist a b = 1)
    (hbc : dist b c = 1) (hca : dist c a = 1) : meanWidth {a, b, c} = 3 / 2 := by
  let v : ℕ → Plane := fun i => ![a, b, c] (Fin.ofNat 3 i)
  have hv : IsConvexCircuit v 3 := by
    refine ⟨by norm_num, rfl, fun i j k hij hjk hk => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
    exact left
  have h := meanWidth_eq_half_perimeter hv
  have corners : (range 3).image v = {a, b, c} := by
    simp [range_add_one, v, Fin.ofNat, insert_comm, pair_comm]
    grind
  rw [corners] at h
  rw [h]
  simp [sum_range_succ, v, Fin.ofNat, hab, hbc, hca]; norm_num

/-- The unit triangle has mean width `3 / 2`. -/
theorem meanWidth_unit_triangle {a b c : Plane} (hab : dist a b = 1) (hbc : dist b c = 1)
    (hca : dist c a = 1) : meanWidth {a, b, c} = 3 / 2 := by
  have square : ∀ {x y : Plane}, dist x y = 1 → (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
    intro x y h
    have := EuclideanSpace.dist_sq_eq x y
    rw [h, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this
    linarith
  have h1 := square hab
  have h2 := square hbc
  have h3 := square hca
  have dot : (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) = 1 / 2 := by linarith
  have area : turn a b c ^ 2 = 3 / 4 := by
    have lagrange : turn a b c ^ 2 + ((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) ^ 2 =
        ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * ((c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2) := by
      rw [turn]; ring
    rw [dot, h1, h3] at lagrange
    linarith
  rcases lt_trichotomy (turn a b c) 0 with h | h | h
  · have left : 0 < turn a c b := by rw [turn] at h ⊢; linarith
    rw [pair_comm b c]
    exact meanWidth_unit_triangle_of_left left (by rwa [dist_comm]) (by rwa [dist_comm])
      (by rwa [dist_comm])
  · rw [h] at area; norm_num at area
  · exact meanWidth_unit_triangle_of_left h hab hbc hca

/-- A rectangle with sides `a` and `b` has mean width `a + b`. -/
theorem meanWidth_rectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    meanWidth {!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]} = a + b := by
  let v : ℕ → Plane := fun i => ![!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]] (Fin.ofNat 4 i)
  have hv : IsConvexCircuit v 4 := by
    refine ⟨by norm_num, rfl, fun i j k hij hjk hk => ?_⟩
    have := mul_pos ha hb
    interval_cases k <;> interval_cases j <;> interval_cases i <;>
      simp [turn, v, Fin.ofNat] <;> nlinarith
  have h := meanWidth_eq_half_perimeter hv
  have corners : (range 4).image v = {!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]} := by
    ext p
    simp only [mem_image, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [v, Fin.ofNat]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩,
        ⟨3, by norm_num, rfl⟩]
  rw [corners] at h
  rw [h]
  simp [sum_range_succ, v, Fin.ofNat, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
    Real.sqrt_sq_eq_abs, abs_of_pos ha, abs_of_pos hb]
  ring

/-- Points inside a convex hull have no larger mean width. -/
theorem meanWidth_le_of_subset_hull {V W : Finset Plane} (hV : V.Nonempty)
    (h : (V : Set Plane) ⊆ convexHull ℝ (W : Set Plane)) : meanWidth V ≤ meanWidth W := by
  have key : ∀ θ, width V θ ≤ width W θ := by
    intro θ
    obtain ⟨x, hx, ex⟩ := exists_high hV (coord θ)
    obtain ⟨y, hy, ey⟩ := exists_low hV (coord θ)
    have h1 := (mem_Icc_of_mem_hull (f := coord θ) (h hx)).2
    have h2 := (mem_Icc_of_mem_hull (f := coord θ) (h hy)).1
    simp only [width, extent]; linarith
  have := integral_mono (continuous_width V) (continuous_width W) key
  simp only [meanWidth]; linarith

/-- A convex circuit inside another is no longer. -/
theorem perimeter_mono {v w : ℕ → Plane} {n m : ℕ} (hv : IsConvexCircuit v n)
    (hw : IsConvexCircuit w m)
    (h : ∀ i < n, v i ∈ convexHull ℝ (((range m).image w : Finset Plane) : Set Plane)) :
    ∑ i ∈ range n, dist (v i) (v (i + 1)) ≤ ∑ i ∈ range m, dist (w i) (w (i + 1)) := by
  have := meanWidth_le_of_subset_hull (V := (range n).image v) (W := (range m).image w)
    ⟨v 0, mem_image_of_mem _ (mem_range.mpr hv.pos)⟩ (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx)
      exact h i (mem_range.mp hi))
  rw [meanWidth_eq_half_perimeter hv, meanWidth_eq_half_perimeter hw] at this
  linarith

/-- No closed tour of the corners of a convex circuit is shorter than the circuit. -/
theorem perimeter_le_tour {v w : ℕ → Plane} {n m : ℕ} (hv : IsConvexCircuit v n) (hm : 0 < m)
    (closed : w m = w 0) (visits : (range n).image v ⊆ (range m).image w) :
    ∑ i ∈ range n, dist (v i) (v (i + 1)) ≤ ∑ i ∈ range m, dist (w i) (w (i + 1)) := by
  have h := meanWidth_le_half_tour ⟨v 0, mem_image_of_mem _ (mem_range.mpr hv.pos)⟩ w hm closed
    visits
  rw [meanWidth_eq_half_perimeter hv] at h
  linarith

/-! ### Averaging the cut bound over all lines -/

open Classical in
/-- In one direction: every line across the shadow of `V` is a cut, and a wire is crossed
by the lines across its own shadow. -/
theorem width_mul_le {V : Finset Plane} (hV : V.Nonempty) {ι : Type} (E : Finset ι)
    (a b : ι → Plane) (c : ι → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (L : ℝ)
    (cut : ∀ C : Set Plane, (∃ x ∈ V, x ∈ C) → (∃ y ∈ V, y ∉ C) →
      L ≤ ∑ e ∈ E with ¬(a e ∈ C ↔ b e ∈ C), c e) (f : Plane →L[ℝ] ℝ) :
    extent V f * L ≤ ∑ e ∈ E, c e * |f (a e) - f (b e)| := by
  obtain ⟨x, hx, ex⟩ := exists_high hV f
  obtain ⟨y, hy, ey⟩ := exists_low hV f
  have order : low V f ≤ high V f := (low_le hx).trans (le_high hx)
  let I : ι → Set ℝ := fun e => Set.Ico (min (f (a e)) (f (b e))) (max (f (a e)) (f (b e)))
  let g : ℝ → ℝ := fun p => ∑ e ∈ E, c e * (I e).indicator 1 p
  have fin : ∀ e, Integrable ((I e).indicator (1 : ℝ → ℝ)) := fun e =>
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))
  have gint : Integrable g := integrable_finsetSum _ fun e _ => (fin e).const_mul _
  have gpos : ∀ p, 0 ≤ g p := fun p => sum_nonneg fun e he =>
    mul_nonneg (hc e he) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have below : ∀ p ∈ Set.Ico (low V f) (high V f), L ≤ g p := by
    intro p hp
    refine (cut {z | f z ≤ p} ⟨y, hy, by simpa [← ey] using hp.1⟩
      ⟨x, hx, by simpa [← ex] using hp.2⟩).trans_eq ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases ha : f (a e) ≤ p <;> by_cases hb : f (b e) ≤ p <;>
      simp [I, Set.indicator, ha, hb, not_le.mp]
  calc extent V f * L = ∫ _ in Set.Ico (low V f) (high V f), L := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le order, smul_eq_mul, extent]
    _ ≤ ∫ p in Set.Ico (low V f) (high V f), g p :=
        setIntegral_mono_on (integrableOn_const (by simp)) gint.integrableOn measurableSet_Ico below
    _ ≤ ∫ p, g p := setIntegral_le_integral gint (Filter.Eventually.of_forall gpos)
    _ = _ := by
        rw [integral_finsetSum _ fun e _ => (fin e).const_mul _]
        refine sum_congr rfl fun e _ => ?_
        rw [integral_const_mul, integral_indicator_one measurableSet_Ico,
          Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs']

open Classical in
/-- **Averaging the cuts.** Suppose that, whenever a set of sites separates two points of
`V`, the wires that it cuts have capacities adding up to at least `L`. Then the total of
capacity times length is at least `L` times the mean width of `V`. -/
theorem meanWidth_mul_le_cost {V : Finset Plane} (hV : V.Nonempty) {ι : Type} (E : Finset ι)
    (a b : ι → Plane) (c : ι → ℝ) (hc : ∀ e ∈ E, 0 ≤ c e) (L : ℝ)
    (cut : ∀ C : Set Plane, (∃ x ∈ V, x ∈ C) → (∃ y ∈ V, y ∉ C) →
      L ≤ ∑ e ∈ E with ¬(a e ∈ C ↔ b e ∈ C), c e) :
    meanWidth V * L ≤ ∑ e ∈ E, c e * dist (a e) (b e) := by
  have h := integral_mono ((continuous_width V).mul (continuous_const (y := L)))
    (continuous_finsetSum E fun e _ => (continuous_const (y := c e)).mul
      (continuous_step (a e) (b e)))
    fun θ => width_mul_le hV E a b c hc L cut (coord θ)
  simp only [Pi.mul_apply] at h
  have steps : ∀ e ∈ E, IntervalIntegrable
      (fun θ => c e * |coord θ (a e) - coord θ (b e)|) volume 0 Real.pi := fun e _ =>
    (continuous_const.mul (continuous_step (a e) (b e))).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum steps] at h
  simp only [intervalIntegral.integral_const_mul, ← map_sub, integral_abs_coord,
    ← dist_eq_norm] at h
  have e : ∑ e ∈ E, c e * (2 * dist (a e) (b e)) = 2 * ∑ e ∈ E, c e * dist (a e) (b e) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e] at h
  rw [meanWidth]; linarith

/-! ### Mean width obeys the rules for prices -/

theorem width_submod {V W : Finset Plane} (h : (V ∩ W).Nonempty) (θ : ℝ) :
    width (V ∪ W) θ + width (V ∩ W) θ ≤ width V θ + width W θ := by
  obtain ⟨p, hp, ep⟩ := exists_high (h.mono inter_subset_union) (coord θ)
  obtain ⟨q, hq, eq⟩ := exists_low (h.mono inter_subset_union) (coord θ)
  obtain ⟨r, hr, er⟩ := exists_high h (coord θ)
  obtain ⟨s, hs, es⟩ := exists_low h (coord θ)
  have hr' := mem_inter.mp hr
  have hs' := mem_inter.mp hs
  have r1 := le_high (f := coord θ) hr'.1
  have r2 := le_high (f := coord θ) hr'.2
  have s1 := low_le (f := coord θ) hs'.1
  have s2 := low_le (f := coord θ) hs'.2
  simp only [width, extent]
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq <;>
    linarith [le_high (f := coord θ) hp, low_le (f := coord θ) hq]

theorem width_convex {ι : Type} [Fintype ι] [Nonempty ι] (x y : ι → Plane) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (θ : ℝ) : width (univ.image fun i => (1 - t) • x i + t • y i) θ ≤
      (1 - t) * width (univ.image x) θ + t * width (univ.image y) θ := by
  have hne : ((univ : Finset ι).image fun i => (1 - t) • x i + t • y i).Nonempty :=
    univ_nonempty.image _
  obtain ⟨p, hp, ep⟩ := exists_high hne (coord θ)
  obtain ⟨q, hq, eq⟩ := exists_low hne (coord θ)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := mem_image.mp hq
  have xi := le_high (f := coord θ) (mem_image_of_mem x (mem_univ i))
  have yi := le_high (f := coord θ) (mem_image_of_mem y (mem_univ i))
  have xj := low_le (f := coord θ) (mem_image_of_mem x (mem_univ j))
  have yj := low_le (f := coord θ) (mem_image_of_mem y (mem_univ j))
  rw [width, extent, ep, eq]
  simp only [map_add, map_smul, smul_eq_mul, width, extent]
  have h1' : 0 ≤ 1 - t := by linarith
  linarith [mul_le_mul_of_nonneg_left xi h1', mul_le_mul_of_nonneg_left yi h0,
    mul_le_mul_of_nonneg_left xj h1', mul_le_mul_of_nonneg_left yj h0]

/-- Mean width satisfies every rule assumed of prices. So the rules are consistent. This
does not show that prices of tensors obey them. -/
theorem meanWidth_isLabelPrice : IsLabelPrice meanWidth where
  mono := meanWidth_mono
  pair := meanWidth_pair
  submod := by
    intro V W h
    have := integral_mono ((continuous_width _).add (continuous_width _))
      ((continuous_width _).add (continuous_width _)) (width_submod h)
    simp only [Pi.add_apply] at this
    rw [intervalIntegral.integral_add ((continuous_width _).intervalIntegrable _ _)
        ((continuous_width _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((continuous_width _).intervalIntegrable _ _)
        ((continuous_width _).intervalIntegrable _ _)] at this
    simp only [meanWidth]; linarith
  convex := by
    intro ι _ _ x y t h0 h1
    have := integral_mono (continuous_width _)
      ((continuous_const.mul (continuous_width _)).add (continuous_const.mul (continuous_width _)))
      (width_convex x y h0 h1)
    simp only [Pi.add_apply] at this
    rw [intervalIntegral.integral_add
        ((continuous_const.mul (continuous_width _)).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_width _)).intervalIntegrable _ _)] at this
    simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at this
    simp only [meanWidth]; linarith
  triangle := by
    intro a b c
    let v : ℕ → Plane := fun i => ![a, b, c] (Fin.ofNat 3 i)
    have corners : ({a, b, c} : Finset Plane) ⊆ (range 3).image v := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_image.mpr ⟨0, by simp, rfl⟩
      · exact mem_image.mpr ⟨1, by simp, rfl⟩
      · exact mem_image.mpr ⟨2, by simp, rfl⟩
    refine (meanWidth_le_half_tour ⟨a, by simp⟩ v (n := 3) (by norm_num) rfl corners).trans_eq ?_
    simp [sum_range_succ, v, Fin.ofNat]

/-! ### Application: random lines

The line `(θ, p)` consists of the points `x` with `coord θ x = p`. A set of lines is
measured by integrating, over `0 ≤ θ ≤ π`, the length of its set of values of `p`. -/

/-- The measure of the lines that meet a set, for `θ` from `0` to `π`. -/
noncomputable def linesMeeting (K : Set Plane) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, volume.real (coord θ '' K)

/-- The shadow of the hull is the whole interval between the extreme shadows. -/
theorem coord_image_hull {S : Finset Plane} (hS : S.Nonempty) (θ : ℝ) :
    coord θ '' convexHull ℝ (S : Set Plane) = Set.Icc (low S (coord θ)) (high S (coord θ)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact mem_Icc_of_mem_hull hx
  · obtain ⟨x, hx, ex⟩ := exists_high hS (coord θ)
    obtain ⟨y, hy, ey⟩ := exists_low hS (coord θ)
    have conv : Convex ℝ (coord θ '' convexHull ℝ (S : Set Plane)) :=
      (convex_convexHull ℝ _).linear_image (coord θ).toLinearMap
    rw [ex, ey]
    exact conv.ordConnected.out ⟨y, subset_convexHull ℝ _ hy, rfl⟩
      ⟨x, subset_convexHull ℝ _ hx, rfl⟩

/-- The lines that meet a convex hull have measure twice its mean width. -/
theorem linesMeeting_hull {S : Finset Plane} (hS : S.Nonempty) :
    linesMeeting (convexHull ℝ (S : Set Plane)) = 2 * meanWidth S := by
  have : ∀ θ, volume.real (coord θ '' convexHull ℝ (S : Set Plane)) = width S θ := by
    intro θ
    obtain ⟨x, hx⟩ := hS
    rw [coord_image_hull ⟨x, hx⟩, Real.volume_real_Icc_of_le ((low_le hx).trans (le_high hx)), width, extent]
  simp only [linesMeeting, this, meanWidth]; ring

/-- The lines that meet a segment have measure twice its length. -/
theorem linesMeeting_segment (a b : Plane) : linesMeeting (segment ℝ a b) = 2 * dist a b := by
  have h := linesMeeting_hull (S := {a, b}) ⟨a, by simp⟩
  rwa [coe_pair, convexHull_pair, meanWidth_pair] at h

/-- The lines through one point have measure zero. -/
theorem linesMeeting_singleton (a : Plane) : linesMeeting {a} = 0 := by
  have h := linesMeeting_segment a a
  rwa [segment_same, dist_self, mul_zero] at h

/-- Counted with multiplicity, the lines that cross a path have measure twice its length. -/
theorem crossings_path (v : ℕ → Plane) (n : ℕ) :
    ∑ i ∈ range n, linesMeeting (segment ℝ (v i) (v (i + 1))) =
      2 * ∑ i ∈ range n, dist (v i) (v (i + 1)) := by
  simp only [linesMeeting_segment, mul_sum]

/-- The measure of the lines that meet both of two sets. -/
noncomputable def linesMeetingBoth (K K' : Set Plane) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, volume.real (coord θ '' K ∩ coord θ '' K')

/-- Every line that meets a set also meets each larger set. -/
theorem linesMeetingBoth_of_subset {K K' : Set Plane} (h : K' ⊆ K) :
    linesMeetingBoth K K' = linesMeeting K' := by
  simp only [linesMeetingBoth, linesMeeting, Set.inter_eq_right.mpr (Set.image_mono h)]

/-- Let the convex circuit `v` lie inside the convex circuit `w`, which is not a single
point. The lines that meet the outer polygon have positive measure, and the share of them
that also meets the inner one is the ratio of the perimeters. -/
theorem share_of_lines {v w : ℕ → Plane} {n m : ℕ} (hv : IsConvexCircuit v n)
    (hw : IsConvexCircuit w m)
    (inside : (((range n).image v : Finset Plane) : Set Plane) ⊆
      convexHull ℝ (((range m).image w : Finset Plane) : Set Plane))
    (corners : ∃ i < m, ∃ j < m, w i ≠ w j) :
    0 < linesMeeting (convexHull ℝ (((range m).image w : Finset Plane) : Set Plane)) ∧
    linesMeetingBoth (convexHull ℝ (((range m).image w : Finset Plane) : Set Plane))
          (convexHull ℝ (((range n).image v : Finset Plane) : Set Plane)) /
        linesMeeting (convexHull ℝ (((range m).image w : Finset Plane) : Set Plane)) =
      (∑ i ∈ range n, dist (v i) (v (i + 1))) / ∑ i ∈ range m, dist (w i) (w (i + 1)) := by
  rw [linesMeetingBoth_of_subset (convexHull_min inside (convex_convexHull ℝ _)),
    linesMeeting_hull ⟨v 0, mem_image_of_mem _ (mem_range.mpr hv.pos)⟩,
    linesMeeting_hull ⟨w 0, mem_image_of_mem _ (mem_range.mpr hw.pos)⟩]
  constructor
  · obtain ⟨i, hi, j, hj, ne⟩ := corners
    have two : ({w i, w j} : Finset Plane) ⊆ (range m).image w := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (mem_range.mpr hi), mem_image_of_mem _ (mem_range.mpr hj)⟩
    have := meanWidth_mono ⟨w i, by simp⟩ two
    rw [meanWidth_pair] at this
    linarith [dist_pos.mpr ne]
  · rw [meanWidth_eq_half_perimeter hv, meanWidth_eq_half_perimeter hw]
    congr 1 <;> ring

/-! ### Application: half the perimeter of the bounding box -/

/-- Half the perimeter of the smallest box with horizontal and vertical sides. -/
noncomputable def boxHalfPerimeter (S : Finset Plane) : ℝ := width S 0 + width S (Real.pi / 2)

theorem width_le_box {S : Finset Plane} (hS : S.Nonempty) (θ : ℝ) :
    width S θ ≤ |Real.cos θ| * width S 0 + |Real.sin θ| * width S (Real.pi / 2) := by
  obtain ⟨x, hx, ex⟩ := exists_high hS (coord θ)
  obtain ⟨y, hy, ey⟩ := exists_low hS (coord θ)
  have x0 := le_high (f := coord 0) hx
  have x1 := le_high (f := coord (Real.pi / 2)) hx
  have y0 := le_high (f := coord 0) hy
  have y1 := le_high (f := coord (Real.pi / 2)) hy
  have x0' := low_le (f := coord 0) hx
  have x1' := low_le (f := coord (Real.pi / 2)) hx
  have y0' := low_le (f := coord 0) hy
  have y1' := low_le (f := coord (Real.pi / 2)) hy
  simp only [coord_apply, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, one_mul, zero_mul, add_zero, zero_add] at x0 x1 y0 y1 x0' x1' y0' y1'
  have h0 : |x 0 - y 0| ≤ width S 0 := abs_le.mpr ⟨by simp only [width, extent]; linarith,
    by simp only [width, extent]; linarith⟩
  have h1 : |x 1 - y 1| ≤ width S (Real.pi / 2) := abs_le.mpr ⟨by simp only [width, extent]; linarith,
    by simp only [width, extent]; linarith⟩
  calc width S θ = Real.cos θ * (x 0 - y 0) + Real.sin θ * (x 1 - y 1) := by
        rw [width, extent, ex, ey, coord_apply, coord_apply]; ring
    _ ≤ |Real.cos θ| * |x 0 - y 0| + |Real.sin θ| * |x 1 - y 1| := by
        rw [← abs_mul, ← abs_mul]; exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ _ := by gcongr

/-- Mean width is at most half the perimeter of the bounding box. -/
theorem meanWidth_le_box {S : Finset Plane} (hS : S.Nonempty) :
    meanWidth S ≤ boxHalfPerimeter S := by
  have hcos : ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| = 2 := by
    have := integral_abs_coord (EuclideanSpace.single 0 1)
    simpa [coord_apply] using this
  have hsin : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    have := integral_abs_coord (EuclideanSpace.single 1 1)
    simpa [coord_apply] using this
  have h := integral_mono (continuous_width S)
    ((Real.continuous_cos.abs.mul continuous_const).add (Real.continuous_sin.abs.mul continuous_const))
    (width_le_box hS)
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add
      ((Real.continuous_cos.abs.mul continuous_const).intervalIntegrable _ _)
      ((Real.continuous_sin.abs.mul continuous_const).intervalIntegrable _ _)] at h
  simp only [Pi.mul_apply, intervalIntegral.integral_mul_const, hcos, hsin] at h
  simp only [meanWidth, boxHalfPerimeter]; linarith

/-- Two mirrored directions together see twice the horizontal and twice the vertical extent. -/
theorem box_le_mirrored {S : Finset Plane} (hS : S.Nonempty) (θ : ℝ) :
    2 * Real.cos θ * width S 0 ≤ width S θ + width S (Real.pi - θ) ∧
      2 * Real.sin θ * width S (Real.pi / 2) ≤ width S θ + width S (Real.pi - θ) := by
  have see : ∀ x ∈ S, ∀ y ∈ S, ∀ φ, |coord φ x - coord φ y| ≤ width S φ := by
    intro x hx y hy φ
    have := le_high (f := coord φ) hx
    have := le_high (f := coord φ) hy
    have := low_le (f := coord φ) hx
    have := low_le (f := coord φ) hy
    exact abs_le.mpr ⟨by simp only [width, extent]; linarith, by simp only [width, extent]; linarith⟩
  constructor
  · obtain ⟨x, hx, ex⟩ := exists_high hS (coord 0)
    obtain ⟨y, hy, ey⟩ := exists_low hS (coord 0)
    have h1 := (le_abs_self _).trans (see x hx y hy θ)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (see x hx y hy (Real.pi - θ)))
    rw [width, extent, ex, ey]
    simp only [coord_apply, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_zero, Real.sin_zero] at *
    linarith
  · obtain ⟨x, hx, ex⟩ := exists_high hS (coord (Real.pi / 2))
    obtain ⟨y, hy, ey⟩ := exists_low hS (coord (Real.pi / 2))
    have h1 := (le_abs_self _).trans (see x hx y hy θ)
    have h2 := (le_abs_self _).trans (see x hx y hy (Real.pi - θ))
    rw [width, extent, ex, ey]
    simp only [coord_apply, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at *
    linarith

/-- The bounding box overestimates by a factor of at most `√2`. -/
theorem box_le_sqrt_two_mul {S : Finset Plane} (hS : S.Nonempty) :
    boxHalfPerimeter S ≤ √2 * meanWidth S := by
  have ii : ∀ a b, IntervalIntegrable (width S) volume a b := fun a b =>
    (continuous_width S).intervalIntegrable a b
  have cr : Continuous fun θ => width S (Real.pi - θ) :=
    (continuous_width S).comp (continuous_const.sub continuous_id)
  have fold : ∫ θ in (0 : ℝ)..Real.pi, width S θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (width S θ + width S (Real.pi - θ)) := by
    rw [intervalIntegral.integral_add (ii _ _) (cr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left (fun θ => width S θ),
      ← intervalIntegral.integral_add_adjacent_intervals (ii 0 (Real.pi / 2)) (ii _ Real.pi)]
    congr 2 <;> ring
  have cs := (continuous_width S).add cr
  have split := intervalIntegral.integral_add_adjacent_intervals
    (cs.intervalIntegrable (μ := volume) 0 (Real.pi / 4)) (cs.intervalIntegrable _ (Real.pi / 2))
  have low4 : ∫ θ in (0 : ℝ)..(Real.pi / 4), 2 * Real.cos θ * width S 0 ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 4), (width S θ + width S (Real.pi - θ)) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((continuous_const.mul Real.continuous_cos).mul continuous_const).intervalIntegrable _ _)
      (cs.intervalIntegrable _ _) fun θ _ => (box_le_mirrored hS θ).1
  have high4 : ∫ θ in (Real.pi / 4)..(Real.pi / 2), 2 * Real.sin θ * width S (Real.pi / 2) ≤
      ∫ θ in (Real.pi / 4)..(Real.pi / 2), (width S θ + width S (Real.pi - θ)) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((continuous_const.mul Real.continuous_sin).mul continuous_const).intervalIntegrable _ _)
      (cs.intervalIntegrable _ _) fun θ _ => (box_le_mirrored hS θ).2
  simp only [Pi.add_apply] at split
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_cos] at low4
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_sin] at high4
  simp only [Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_zero, Real.cos_pi_div_two,
    sub_zero] at low4 high4
  have two : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have bound : √2 * boxHalfPerimeter S ≤ 2 * meanWidth S := by
    simp only [boxHalfPerimeter, meanWidth]; rw [fold]; linarith
  have := mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg 2)
  rw [← mul_assoc, two] at this
  linarith

/-- For a rectangle along the axes, the box is the rectangle itself. -/
theorem box_rectangle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    boxHalfPerimeter {!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]} =
      meanWidth {!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]} := by
  rw [meanWidth_rectangle ha hb]
  set S : Finset Plane := {!₂[0, 0], !₂[a, 0], !₂[a, b], !₂[0, b]} with hS
  have hne : S.Nonempty := ⟨!₂[0, 0], by simp [hS]⟩
  have lower := meanWidth_le_box hne
  rw [meanWidth_rectangle ha hb] at lower
  refine le_antisymm ?_ lower
  have bound : ∀ θ, ∀ m : ℝ, (∀ x ∈ S, 0 ≤ coord θ x ∧ coord θ x ≤ m) → width S θ ≤ m := by
    intro θ m h
    obtain ⟨x, hx, ex⟩ := exists_high hne (coord θ)
    obtain ⟨y, hy, ey⟩ := exists_low hne (coord θ)
    rw [width, extent, ex, ey]
    linarith [(h x hx).2, (h y hy).1]
  have h0 := bound 0 a (by simp [hS, coord_apply, ha.le])
  have h1 := bound (Real.pi / 2) b (by simp [hS, coord_apply, hb.le])
  rw [boxHalfPerimeter]; linarith

/-- For the ends of a diagonal of the unit square, the box is `√2` times too large. -/
theorem box_diagonal :
    boxHalfPerimeter {!₂[0, 0], !₂[1, 1]} = √2 * meanWidth {!₂[0, 0], !₂[1, 1]} := by
  rw [meanWidth_pair, boxHalfPerimeter, width_pair, width_pair, EuclideanSpace.dist_eq]
  have two : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp [coord_apply, Fin.sum_univ_two, Real.dist_eq]
  norm_num [two]

end ATG.Geometry.MeanWidth
