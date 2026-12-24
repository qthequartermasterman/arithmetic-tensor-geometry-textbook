import ATG.Geometry.MeanWidth
import ATG.Tensor.Cuts

/-!
# The cost of an exact network with sites in the plane

The people stand at some of the sites of a network. The other sites are relays, which hold
no label. If the network shares one of `q` labels among the people, every cut that separates
them carries at least `q` values (`shared_le_crossing_product`). Averaging these cuts over
all lines gives the cost bound (`exact_network_cost`).
-/

open Finset

namespace ATG.Geometry.MeanWidth

open PlanarPrice ATG.Tensor.Cuts

variable {Site : Type} [Fintype Site] [DecidableEq Site] {K : Type} [Field K]

/-- The output of a site when the people `P` share one of `q` labels. A person holds a label.
For a relay the condition `v ∈ P` is false, so its output has exactly one value. -/
abbrev Output (P : Finset Site) (q : ℕ) (v : Site) : Type := v ∈ P → Fin q

/-- One of `q` labels shared among the people `P`: the coefficient is `1` if all of them
hold the same label and `0` otherwise. -/
def sharedAmong (K : Type) [Field K] (P : Finset Site) (q : ℕ) : (∀ v, Output P q v) → K :=
  fun i => if ∀ v (hv : v ∈ P) w (hw : w ∈ P), i v hv = i w hw then 1 else 0

/-- Keep the rows and columns in which the people on each side hold equal labels. The relays
offer no choice, so this leaves an identity matrix. -/
theorem flattening_sharedAmong_submatrix {P : Finset Site} (q : ℕ) {S : Finset Site}
    (inside : ∃ v ∈ P, v ∈ S) (outside : ∃ v ∈ P, v ∉ S) :
    (flattening S (sharedAmong K P q)).submatrix (fun l _ _ => l) (fun m _ _ => m) = 1 := by
  obtain ⟨s, hsP, hs⟩ := inside
  obtain ⟨u, huP, hu⟩ := outside
  ext l m
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  refine if_congr ⟨fun equal => ?_, ?_⟩ rfl rfl
  · have := equal s hsP u huP
    rwa [joinLabels_mem S _ _ ⟨s, hs⟩, joinLabels_notMem S _ _ ⟨u, hu⟩] at this
  · rintro rfl
    have constant : ∀ v (hv : v ∈ P),
        joinLabels (O := Output P q) S (fun _ _ => l) (fun _ _ => l) v hv = l := by
      intro v hv
      by_cases h : v ∈ S
      · rw [joinLabels_mem (O := Output P q) S _ _ ⟨v, h⟩]
      · rw [joinLabels_notMem (O := Output P q) S _ _ ⟨v, h⟩]
    exact fun v hv w hw => (constant v hv).trans (constant w hw).symm

variable {E : Type} [Fintype E] [DecidableEq E] {G : Multigraph Site E} {X : E → Type}
  [∀ e, Fintype (X e)]

/-- Every cut that separates the people must carry the label, also with relays. -/
theorem shared_le_crossing_product {P : Finset Site} {q : ℕ} (t : Arrays G K (Output P q) X)
    (h : network G t = sharedAmong K P q) {S : Finset Site} (inside : ∃ v ∈ P, v ∈ S)
    (outside : ∃ v ∈ P, v ∉ S) : q ≤ crossingProduct G X S := by
  have bound := Matrix.rank_submatrix_le (flattening S (sharedAmong K P q))
    (fun (l : Fin q) _ _ => l) (fun (m : Fin q) _ _ => m)
  rw [flattening_sharedAmong_submatrix q inside outside, Matrix.rank_one, Fintype.card_fin]
    at bound
  exact bound.trans (h ▸ rank_le_crossing_product S t)

/-- **The cost of an exact network.** The sites stand at points of the plane, and the wires
are straight. If the network shares one of `q` labels among the people `P`, its cost is at
least the mean width of their positions times `log₂ q`. -/
theorem exact_network_cost {P : Finset Site} (people : P.Nonempty) {q : ℕ}
    (t : Arrays G K (Output P q) X) (h : network G t = sharedAmong K P q)
    (position : Site → Plane) :
    meanWidth (P.image position) * Real.logb 2 q ≤
      ∑ e, Real.logb 2 (Fintype.card (X e)) * dist (position (G.tail e)) (position (G.head e)) := by
  classical
  have capacity : ∀ e, 0 ≤ Real.logb 2 (Fintype.card (X e)) := fun e => by
    rcases Nat.eq_zero_or_pos (Fintype.card (X e)) with h0 | h1
    · simp [h0]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h1)
  refine meanWidth_mul_le_cost (people.image position) univ (fun e => position (G.tail e))
    (fun e => position (G.head e)) _ (fun e _ => capacity e) _ fun C hin hout => ?_
  -- The sites that stand in `C` form a cut of the network.
  let S : Finset Site := {v | position v ∈ C}
  have mem : ∀ v, v ∈ S ↔ position v ∈ C := fun v => by simp [S]
  have cut : q ≤ crossingProduct G X S := by
    obtain ⟨_, hx, hxC⟩ := hin
    obtain ⟨_, hy, hyC⟩ := hout
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact shared_le_crossing_product t h ⟨v, hv, (mem v).mpr hxC⟩
      ⟨w, hw, fun hS => hyC ((mem w).mp hS)⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using sum_nonneg fun e _ => capacity e
  -- The logarithm turns the product of the dimensions into the sum of the capacities.
  have nonzero : ∀ e ∈ ({e | G.Crosses S e} : Finset E), (Fintype.card (X e) : ℝ) ≠ 0 := by
    have : crossingProduct G X S ≠ 0 := by omega
    exact fun e he => by exact_mod_cast prod_ne_zero_iff.mp this e he
  calc Real.logb 2 q ≤ Real.logb 2 (crossingProduct G X S) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hq) (by exact_mod_cast cut)
    _ = ∑ e with G.Crosses S e, Real.logb 2 (Fintype.card (X e)) := by
        rw [crossingProduct, Nat.cast_prod, Real.logb_prod _ _ nonzero]
    _ = _ := sum_congr (by ext e; simp [Multigraph.Crosses, mem]) fun _ _ => rfl

end ATG.Geometry.MeanWidth
