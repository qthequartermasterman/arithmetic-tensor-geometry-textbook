import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# In the plane, geometry forces the price of a shared label

Suppose each finite set of points in the plane has a price, two points cost their
distance, and the price satisfies the rules in `IsLabelPrice`. Then the corners of
a convex polygon cost exactly half its perimeter.

1. **Hull.** Points inside the convex hull are free (`price_le_of_subset_hull`).
2. **Upper bound.** Add one corner at a time (`price_le_half_path`).
3. **Translation.** Moving every point together changes nothing (`price_translate`).
4. **Segments.** Adding a segment costs at least its length (`price_add_segment`).
5. **Edges.** Sums of edges of a convex polygon are differences of its points
   (`edge_sum_mem_hull`).
6. **Midpoint.** Compare the polygon with its mirror image (`price_eq_half_perimeter`).

Steps 1–4 come from the proof of Theorem 5.3 in *Euclidean Geometry in the
Asymptotic Spectrum of Tensors* (OpenAI, November 2026). The paper uses the last
steps for triangles and reaches other shapes by approximation. Here they are
applied to the polygon itself. That tensors have prices satisfying these rules is
an assumption, not a result of this file.
-/

open Finset

namespace ATG.Geometry.PlanarPrice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The rules used for the price per bit of a label shared at a finite set of points. -/
structure IsLabelPrice (δ : Finset E → ℝ) : Prop where
  /-- Dropping points does not raise the price. -/
  mono : ∀ {V W : Finset E}, V.Nonempty → V ⊆ W → δ V ≤ δ W
  /-- Two points cost their distance. -/
  pair : ∀ a b : E, δ {a, b} = dist a b
  /-- Copying inequality for sets that meet. -/
  submod : ∀ {V W : Finset E}, (V ∩ W).Nonempty → δ (V ∪ W) + δ (V ∩ W) ≤ δ V + δ W
  /-- The price is convex when all the points move at once. -/
  convex : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x y : ι → E) (t : ℝ), 0 ≤ t → t ≤ 1 →
    δ (univ.image fun i => (1 - t) • x i + t • y i) ≤
      (1 - t) * δ (univ.image x) + t * δ (univ.image y)
  /-- Three points cost at most half the perimeter of their triangle. -/
  triangle : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2

variable {δ : Finset E → ℝ}

theorem price_singleton (h : IsLabelPrice δ) (a : E) : δ {a} = 0 := by
  simpa using h.pair a a

theorem price_nonneg (h : IsLabelPrice δ) {V : Finset E} (hV : V.Nonempty) : 0 ≤ δ V := by
  obtain ⟨a, ha⟩ := hV
  rw [← price_singleton h a]
  exact h.mono (singleton_nonempty a) (singleton_subset_iff.mpr ha)

/-! ### Step 1: points in the hull are free -/

theorem price_insert_le (h : IsLabelPrice δ) {V : Finset E} {z : E}
    (hz : z ∈ convexHull ℝ (V : Set E)) : δ (insert z V) ≤ δ V := by
  have leg : ∀ w : E, univ.image (fun o : Option V => o.elim w Subtype.val) = insert w V := by
    intro w; ext p; simp [Option.exists, eq_comm]
  have convexSet : Convex ℝ {w : E | δ (insert w V) ≤ δ V} := by
    intro x hx y hy s t hs ht hst
    have bound := h.convex (fun o : Option V => o.elim x Subtype.val)
      (fun o : Option V => o.elim y Subtype.val) t ht (by linarith)
    have same : (fun o : Option V => (1 - t) • o.elim x Subtype.val + t • o.elim y Subtype.val) =
        fun o : Option V => o.elim (s • x + t • y) Subtype.val := by
      funext o
      cases o with
      | none => simp [← hst]
      | some p => simp [← add_smul]
    rw [same, leg, leg, leg] at bound
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hs' : 0 ≤ 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx hs', mul_le_mul_of_nonneg_left hy ht]
  refine convexHull_min (fun w hw => ?_) convexSet hz
  simp [insert_eq_of_mem (mem_coe.mp hw)]

theorem price_le_of_subset_hull (h : IsLabelPrice δ) {V W : Finset E}
    (hW : W.Nonempty) (sub : (W : Set E) ⊆ convexHull ℝ (V : Set E)) : δ W ≤ δ V := by
  have grow : ∀ U : Finset E, (U : Set E) ⊆ convexHull ℝ (V : Set E) → δ (U ∪ V) ≤ δ V := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hs
      rw [coe_insert, Set.insert_subset_iff] at hs
      rw [insert_union]
      refine (price_insert_le h ?_).trans (ih hs.2)
      exact convexHull_mono (by simp) hs.1
  exact (h.mono hW subset_union_left).trans (grow W sub)

/-! ### Step 2: add one corner at a time -/

/-- The corners `v 0, …, v m`, visited in order and closed up, cost at most half
the length of that closed path. The order can be any order at all. -/
theorem price_le_half_path (h : IsLabelPrice δ) (v : ℕ → E) (m : ℕ) :
    δ ((range (m + 1)).image v) ≤
      ((∑ i ∈ range m, dist (v i) (v (i + 1))) + dist (v m) (v 0)) / 2 := by
  induction m with
  | zero => simp [price_singleton h]
  | succ m ih =>
    set V := (range (m + 1)).image v
    have first : v 0 ∈ V := mem_image_of_mem v (by simp)
    have last : v m ∈ V := mem_image_of_mem v (by simp)
    have both : ({v m, v 0} : Finset E) ⊆ V ∩ {v m, v (m + 1), v 0} := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [first, last]
    have union : (range (m + 1 + 1)).image v = V ∪ {v m, v (m + 1), v 0} := by
      rw [range_add_one, image_insert]
      ext p
      simp only [mem_insert, mem_union, mem_singleton]
      constructor
      · rintro (rfl | hp)
        · simp
        · exact Or.inl hp
      · rintro (hp | rfl | rfl | rfl)
        · exact Or.inr hp
        · exact Or.inr last
        · exact Or.inl rfl
        · exact Or.inr first
    have overlap := h.mono (insert_nonempty _ _) both
    rw [h.pair] at overlap
    have step := h.submod ((insert_nonempty _ _).mono both)
    have tri := h.triangle (v m) (v (m + 1)) (v 0)
    rw [union, sum_range_succ]
    rw [dist_comm (v 0) (v m)] at tri
    linarith

/-! ### Step 3: translation -/

theorem translate_bounded (h : IsLabelPrice δ) {V : Finset E} (hV : V.Nonempty) :
    ∃ C, ∀ w, δ (V.image (· + w)) ≤ C := by
  induction hV using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨0, fun w => by simp [price_singleton h]⟩
  | cons a s ha hs ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨b, hb⟩ := hs
    refine ⟨C + dist a b, fun w => ?_⟩
    have mem : b + w ∈ s.image (· + w) ∩ {a + w, b + w} := by
      simp [hb]
    have eq : (cons a s ha).image (· + w) = s.image (· + w) ∪ {a + w, b + w} := by
      ext p
      simp only [cons_eq_insert, image_insert, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro (rfl | hp) <;> simp_all
      · rintro (hp | rfl | rfl)
        · exact Or.inr hp
        · exact Or.inl rfl
        · exact Or.inr (mem_image_of_mem _ hb)
    have step := h.submod ⟨_, mem⟩
    have := price_nonneg h ⟨_, mem⟩
    rw [h.pair, dist_add_right] at step
    rw [eq]
    linarith [hC w]

theorem price_translate_le (h : IsLabelPrice δ) {V : Finset E} (hV : V.Nonempty) (w : E) :
    δ (V.image (· + w)) ≤ δ V := by
  obtain ⟨C, hC⟩ := translate_bounded h hV
  by_contra! lt
  obtain ⟨N, hN⟩ := exists_nat_gt ((C - δ V) / (δ (V.image (· + w)) - δ V))
  have gap : 0 < δ (V.image (· + w)) - δ V := by linarith
  have gapN := (div_lt_iff₀ gap).mp hN
  -- Compare the shift by `w` with the shift by `(N + 1) • w`.
  have pos : (0 : ℝ) < N + 1 := by positivity
  have : Nonempty V := hV.to_subtype
  have conv := h.convex (fun p : V => (p : E)) (fun p : V => (p : E) + ((N : ℝ) + 1) • w)
    (1 / ((N : ℝ) + 1)) (by positivity) ((div_le_one pos).mpr (by linarith [N.cast_nonneg (α := ℝ)]))
  have start : univ.image (fun p : V => (p : E)) = V := by ext p; simp
  have far : univ.image (fun p : V => (p : E) + ((N : ℝ) + 1) • w) =
      V.image (· + ((N : ℝ) + 1) • w) := by
    ext p; simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
  have near : univ.image (fun p : V => (1 - 1 / ((N : ℝ) + 1)) • (p : E) +
      (1 / ((N : ℝ) + 1)) • ((p : E) + ((N : ℝ) + 1) • w)) = V.image (· + w) := by
    have pt : ∀ p : E, (1 - 1 / ((N : ℝ) + 1)) • p +
        (1 / ((N : ℝ) + 1)) • (p + ((N : ℝ) + 1) • w) = p + w := by
      intro p
      rw [smul_add, smul_smul, one_div_mul_cancel pos.ne', one_smul, ← add_assoc, ← add_smul]
      simp
    simp only [pt]
    ext p; simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
  rw [near, start, far] at conv
  have bound := hC (((N : ℝ) + 1) • w)
  have scaled : ((N : ℝ) + 1) * δ (V.image (· + w)) ≤ N * δ V + C := by
    calc ((N : ℝ) + 1) * δ (V.image (· + w))
        ≤ ((N : ℝ) + 1) * ((1 - 1 / ((N : ℝ) + 1)) * δ V +
            1 / ((N : ℝ) + 1) * δ (V.image (· + ((N : ℝ) + 1) • w))) :=
          mul_le_mul_of_nonneg_left conv pos.le
      _ = N * δ V + δ (V.image (· + ((N : ℝ) + 1) • w)) := by field_simp; ring
      _ ≤ N * δ V + C := by linarith
  linarith

/-- Moving every point by the same vector does not change the price. -/
theorem price_translate (h : IsLabelPrice δ) {V : Finset E} (hV : V.Nonempty) (w : E) :
    δ (V.image (· + w)) = δ V := by
  refine le_antisymm (price_translate_le h hV w) ?_
  have back := price_translate_le h (hV.image (· + w)) (-w)
  rw [image_image] at back
  simpa only [Function.comp_def, add_neg_cancel_right, image_id'] using back

/-! ### Step 4: a segment costs at least its length -/

theorem price_add_segment (h : IsLabelPrice δ) {V : Finset E} (hV : V.Nonempty) (w : E) :
    δ V + ‖w‖ ≤ δ (V ∪ V.image (· + w)) := by
  let U : ℕ → Finset E := fun m => (range (m + 1)).biUnion fun j => V.image (· + (j : ℝ) • w)
  have layer : ∀ {m j : ℕ}, j ≤ m → V.image (· + (j : ℝ) • w) ⊆ U m := fun hj =>
    subset_biUnion_of_mem (fun j : ℕ => V.image (· + (j : ℝ) • w)) (by simp; omega)
  set D := δ (V ∪ V.image (· + w))
  have upper : ∀ m : ℕ, δ (U m) ≤ δ V + m * (D - δ V) := by
    intro m
    induction m with
    | zero => simp [U, -image_add_right]
    | succ m ih =>
      set B := (V ∪ V.image (· + w)).image (· + (m : ℝ) • w)
      have split : B = V.image (· + (m : ℝ) • w) ∪ V.image (· + ((m + 1 : ℕ) : ℝ) • w) := by
        simp only [B, image_union, image_image, Function.comp_def]
        congr 1
        refine image_congr fun p _ => ?_
        push_cast
        rw [add_smul, one_smul]; abel
      have union : U (m + 1) = U m ∪ B := by
        have : U (m + 1) = V.image (· + ((m + 1 : ℕ) : ℝ) • w) ∪ U m := by
          simp only [U]; rw [range_add_one (n := m + 1), biUnion_insert]
        rw [this, split, ← union_assoc, union_eq_left.mpr (layer le_rfl), union_comm]
      have inter : V.image (· + (m : ℝ) • w) ⊆ U m ∩ B :=
        subset_inter (layer le_rfl) (split ▸ subset_union_left)
      have ne := hV.image (· + (m : ℝ) • w)
      have step := h.submod (ne.mono inter)
      have low := h.mono ne inter
      rw [price_translate h hV] at low
      have shift : δ B = D := price_translate h (hV.mono subset_union_left) _
      rw [union]
      push_cast
      linarith
  have lower : ∀ m : ℕ, m * ‖w‖ ≤ δ (U m) := by
    intro m
    obtain ⟨a, ha⟩ := hV
    have sub : ({a, a + (m : ℝ) • w} : Finset E) ⊆ U m := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact layer (Nat.zero_le m) (mem_image.mpr ⟨p, ha, by simp⟩)
      · exact layer le_rfl (mem_image_of_mem _ ha)
    have := h.mono (insert_nonempty _ _) sub
    rwa [h.pair, dist_self_add_right, norm_smul, Real.norm_natCast] at this
  by_contra! lt
  obtain ⟨m, hm⟩ := exists_nat_gt (δ V / (‖w‖ - (D - δ V)))
  have := (div_lt_iff₀ (by linarith)).mp hm
  nlinarith [upper m, lower m]

/-- All sums of some of the first `m` vectors `e 0, …, e (m - 1)`. -/
def partialSums (e : ℕ → E) (m : ℕ) : Finset E :=
  (range m).powerset.image fun P => ∑ i ∈ P, e i

theorem sum_norm_le_price (h : IsLabelPrice δ) (e : ℕ → E) (m : ℕ) :
    ∑ i ∈ range m, ‖e i‖ ≤ δ (partialSums e m) := by
  induction m with
  | zero => simp [partialSums, price_singleton h]
  | succ m ih =>
    have ne : (partialSums e m).Nonempty := (powerset_nonempty _).image _
    have grow : partialSums e m ∪ (partialSums e m).image (· + e m) ⊆ partialSums e (m + 1) := by
      intro p hp
      simp only [partialSums, mem_union, mem_image, mem_powerset] at hp ⊢
      rcases hp with ⟨P, hP, rfl⟩ | ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      · exact ⟨P, hP.trans (range_mono (Nat.le_succ m)), rfl⟩
      · have fresh : m ∉ P := fun hm => by simpa using hP hm
        refine ⟨insert m P, ?_, by rw [sum_insert fresh, add_comm]⟩
        rw [range_add_one]; exact insert_subset_insert m hP
    rw [sum_range_succ]
    exact (by linarith : _ ≤ δ (partialSums e m) + ‖e m‖).trans
      ((price_add_segment h ne (e m)).trans (h.mono (ne.mono subset_union_left) grow))

/-! ### Step 6: compare with the mirror image -/

/-- The result for any closed path whose sums of edges stay inside the hull of the
differences of its corners. Step 5 shows that convex polygons have this property. -/
theorem price_eq_of_edge_sums (h : IsLabelPrice δ) (v : ℕ → E) {n : ℕ} (hn : 0 < n)
    (closed : v n = v 0)
    (edges : ∀ P ⊆ range n, ∑ i ∈ P, (v (i + 1) - v i) ∈
      convexHull ℝ {d : E | ∃ i < n, ∃ j < n, d = v i - v j}) :
    δ ((range n).image v) = (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set per := ∑ i ∈ range (k + 1), dist (v i) (v (i + 1)) with hper
  have up : δ ((range (k + 1)).image v) ≤ per / 2 := by
    have := price_le_half_path h v k
    rwa [← closed, ← sum_range_succ (fun i => dist (v i) (v (i + 1)))] at this
  have down : δ ((range (k + 1)).image fun i => -v i) ≤ per / 2 := by
    have := price_le_half_path h (fun i => -v i) k
    simp only [dist_neg_neg] at this
    rwa [← closed, ← sum_range_succ (fun i => dist (v i) (v (i + 1)))] at this
  -- The half differences, as the midpoint of the polygon and its mirror image.
  let I := Fin (k + 1) × Fin (k + 1)
  let M : Finset E := univ.image fun p : I => (1 - (1 / 2 : ℝ)) • v p.1 + (1 / 2 : ℝ) • (-v p.2)
  have middle : δ M ≤ (1 - 1 / 2) * δ ((range (k + 1)).image v) +
      1 / 2 * δ ((range (k + 1)).image fun i => -v i) := by
    have := h.convex (fun p : I => v p.1) (fun p : I => -v p.2) (1 / 2) (by norm_num) (by norm_num)
    have left : univ.image (fun p : I => v p.1) = (range (k + 1)).image v := by
      ext p
      simp only [mem_image, mem_univ, true_and, mem_range, I, Prod.exists]
      exact ⟨fun ⟨a, _, e⟩ => ⟨a, a.2, e⟩, fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, 0, e⟩⟩
    have right : univ.image (fun p : I => -v p.2) = (range (k + 1)).image fun i => -v i := by
      ext p
      simp only [mem_image, mem_univ, true_and, mem_range, I, Prod.exists]
      exact ⟨fun ⟨_, a, e⟩ => ⟨a, a.2, e⟩, fun ⟨a, ha, e⟩ => ⟨0, ⟨a, ha⟩, e⟩⟩
    rwa [left, right] at this
  -- Sums of half edges lie in its hull.
  have low : per / 2 ≤ δ M := by
    let e : ℕ → E := fun i => (1 / 2 : ℝ) • (v (i + 1) - v i)
    have len : ∑ i ∈ range (k + 1), ‖e i‖ = per / 2 := by
      rw [hper, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [norm_smul, dist_comm, dist_eq_norm]; norm_num; ring
    rw [← len]
    refine (sum_norm_le_price h e (k + 1)).trans (price_le_of_subset_hull h ?_ ?_)
    · exact (powerset_nonempty _).image _
    · intro p hp
      simp only [partialSums, coe_image, Set.mem_image, mem_coe, mem_powerset] at hp
      obtain ⟨P, hP, rfl⟩ := hp
      have inside := edges P hP
      have half := Set.smul_mem_smul_set (a := (1 / 2 : ℝ)) inside
      rw [← convexHull_smul, smul_sum] at half
      refine convexHull_mono ?_ half
      rintro _ ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩
      simp only [M, coe_image, coe_univ, Set.image_univ, Set.mem_range]
      refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_⟩
      simp only [smul_sub, smul_neg]
      norm_num [sub_eq_add_neg]
  linarith

/-! ### Step 5: sums of edges of a convex polygon -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `a b c`. It is positive when the triangle
turns left. -/
def turn (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- `v 0, …, v (n - 1)` are the corners of a convex polygon in counterclockwise order,
and `v n = v 0` closes it. -/
structure IsConvexPolygon (v : ℕ → Plane) (n : ℕ) : Prop where
  three_le : 3 ≤ n
  closed : v n = v 0
  left_turn : ∀ i j k, i < j → j < k → k < n → 0 < turn (v i) (v j) (v k)

/-- The unit square, as a check that the definition accepts an ordinary polygon. -/
theorem square_isConvexPolygon :
    IsConvexPolygon (fun i => ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] (Fin.ofNat 4 i)) 4 where
  three_le := by norm_num
  closed := rfl
  left_turn := by
    intro i j k hij hjk hk
    interval_cases k <;> interval_cases j <;> interval_cases i <;> norm_num [turn, Fin.ofNat]

/-- Four corners in order cannot alternate high, low, high, low: the diagonals of a
convex quadrilateral cross. -/
theorem no_alternation {a b c d : Plane} (abc : 0 < turn a b c) (abd : 0 < turn a b d)
    (acd : 0 < turn a c d) (bcd : 0 < turn b c d) (f : Plane →L[ℝ] ℝ) {M : ℝ}
    (ha : f a ≤ M) (hc : f c ≤ M) (hd : M < f d) : f b ≤ M := by
  have coord : ∀ p : Plane, f p = p 0 * f (EuclideanSpace.single 0 1) +
      p 1 * f (EuclideanSpace.single 1 1) := by
    intro p
    have : p = p 0 • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp
  have cross : turn b c d * f a + turn a b d * f c = turn a c d * f b + turn a b c * f d := by
    rw [coord a, coord b, coord c, coord d]; simp only [turn]; ring
  have total : turn b c d + turn a b d = turn a c d + turn a b c := by simp only [turn]; ring
  by_contra! hb
  have scaled := congrArg (· * M) total
  simp only [add_mul] at scaled
  linarith [mul_le_mul_of_nonneg_left ha bcd.le, mul_le_mul_of_nonneg_left hc abd.le,
    mul_lt_mul_of_pos_left hb acd, mul_lt_mul_of_pos_left hd abc]

/-- Around a convex polygon a linear function rises once and falls once, so its total
variation is at most twice its range. The proof adds one corner at a time. -/
theorem variation_le (v : ℕ → Plane) {n : ℕ}
    (left : ∀ i j k, i < j → j < k → k < n → 0 < turn (v i) (v j) (v k))
    (f : Plane →L[ℝ] ℝ) (m : ℕ) (hm : m < n) :
    ∃ a ≤ m, ∃ b ≤ m, (∀ j ≤ m, f (v b) ≤ f (v j) ∧ f (v j) ≤ f (v a)) ∧
      (∑ i ∈ range m, |f (v (i + 1)) - f (v i)|) + |f (v 0) - f (v m)| ≤
        2 * (f (v a) - f (v b)) := by
  induction m with
  | zero => exact ⟨0, le_rfl, 0, le_rfl, fun j hj => by simp [Nat.le_zero.mp hj], by simp⟩
  | succ m ih =>
    obtain ⟨a, ha, b, hb, range_ab, var⟩ := ih (by omega)
    have h0 := range_ab 0 (Nat.zero_le m)
    have hm' := range_ab m le_rfl
    rw [sum_range_succ]
    -- If the new corner is beyond both neighbors, the old extreme was at a neighbor.
    have beyond : ∀ (g : Plane →L[ℝ] ℝ) (M : ℝ), g (v 0) ≤ M → g (v m) ≤ M →
        M < g (v (m + 1)) → ∀ j ≤ m, g (v j) ≤ M := by
      intro g M g0 gm gz j hj
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · exact g0
      rcases hj.eq_or_lt with rfl | lt
      · exact gm
      exact no_alternation (left 0 j m pos lt (by omega)) (left 0 j (m + 1) pos (by omega) hm)
        (left 0 m (m + 1) (by omega) (by omega) hm) (left j m (m + 1) lt (by omega) hm) g g0 gm gz
    by_cases high : max (f (v 0)) (f (v m)) < f (v (m + 1))
    · have top := beyond f _ (le_max_left _ _) (le_max_right _ _) high
      have topa := top a ha
      refine ⟨m + 1, le_rfl, b, by omega, fun j hj => ?_, ?_⟩
      · rcases hj.eq_or_lt with rfl | lt
        · exact ⟨by linarith [le_max_left (f (v 0)) (f (v m))], le_rfl⟩
        · exact ⟨(range_ab j (by omega)).1, (top j (by omega)).trans high.le⟩
      · grind
    · by_cases low : f (v (m + 1)) < min (f (v 0)) (f (v m))
      · have bot : ∀ j ≤ m, min (f (v 0)) (f (v m)) ≤ f (v j) := by
          intro j hj
          have := beyond (-f) (-min (f (v 0)) (f (v m))) (by simp) (by simp) (by simpa using low) j hj
          simpa using this
        have botb := bot b hb
        refine ⟨a, by omega, m + 1, le_rfl, fun j hj => ?_, ?_⟩
        · rcases hj.eq_or_lt with rfl | lt
          · exact ⟨le_rfl, by linarith [min_le_left (f (v 0)) (f (v m))]⟩
          · exact ⟨low.le.trans (bot j (by omega)), (range_ab j (by omega)).2⟩
        · grind
      · refine ⟨a, by omega, b, by omega, fun j hj => ?_, ?_⟩
        · rcases hj.eq_or_lt with rfl | lt
          · constructor <;> grind
          · exact range_ab j (by omega)
        · grind

/-- Every sum of edges of a convex polygon lies in the hull of the differences of
its corners. Otherwise a line would separate them, against `variation_le`. -/
theorem edge_sum_mem_hull {v : ℕ → Plane} {n : ℕ} (hv : IsConvexPolygon v n)
    (P : Finset ℕ) (hP : P ⊆ range n) :
    ∑ i ∈ P, (v (i + 1) - v i) ∈ convexHull ℝ {d : Plane | ∃ i < n, ∃ j < n, d = v i - v j} := by
  have three := hv.three_le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set D := {d : Plane | ∃ i < m + 1, ∃ j < m + 1, d = v i - v j}
  have finite : D.Finite := by
    refine ((range (m + 1) ×ˢ range (m + 1)).image fun p => v p.1 - v p.2).finite_toSet.subset ?_
    rintro _ ⟨i, hi, j, hj, rfl⟩
    exact mem_coe.mpr (mem_image.mpr ⟨(i, j), by simp [hi, hj], rfl⟩)
  by_contra out
  obtain ⟨f, u, inside, outside⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ D) (finite.isClosed_convexHull ℝ) out
  obtain ⟨a, ha, b, hb, -, var⟩ := variation_le v hv.left_turn f m (by omega)
  have diff := inside _ (subset_convexHull ℝ D ⟨a, by omega, b, by omega, rfl⟩)
  rw [← hv.closed, ← sum_range_succ (fun i => |f (v (i + 1)) - f (v i)|)] at var
  have around : ∑ i ∈ range (m + 1), (f (v (i + 1)) - f (v i)) = 0 := by
    rw [sum_range_sub (fun i => f (v i)), hv.closed, sub_self]
  have positive : ∑ i ∈ P, (f (v (i + 1)) - f (v i)) ≤
      ∑ i ∈ range (m + 1), (|f (v (i + 1)) - f (v i)| + (f (v (i + 1)) - f (v i))) / 2 := by
    calc _ ≤ ∑ i ∈ P, (|f (v (i + 1)) - f (v i)| + (f (v (i + 1)) - f (v i))) / 2 :=
          sum_le_sum fun i _ => by linarith [le_abs_self (f (v (i + 1)) - f (v i))]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP fun i _ _ => by
          linarith [neg_abs_le (f (v (i + 1)) - f (v i))]
  rw [← sum_div, sum_add_distrib, around] at positive
  simp only [map_sum, map_sub] at outside diff
  linarith

/-- **Geometry forces the price.** The corners of a convex polygon cost exactly half
its perimeter. -/
theorem price_eq_half_perimeter {δ : Finset Plane → ℝ} (h : IsLabelPrice δ) {v : ℕ → Plane}
    {n : ℕ} (hv : IsConvexPolygon v n) :
    δ ((range n).image v) = (∑ i ∈ range n, dist (v i) (v (i + 1))) / 2 :=
  price_eq_of_edge_sums h v (by have := hv.three_le; omega) hv.closed (edge_sum_mem_hull hv)

end ATG.Geometry.PlanarPrice
