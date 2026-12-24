import ATG.Tensor.ExactNetwork
import ATG.Tensor.LocalMaps
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Many copies

Three-site networks that share a label more cheaply than the path. The arguments
follow chapter 4:

1. A table assigns to each label a value on each wire. Each site sees two of the three
   values, and accepts a label when both agree with the table. The network realizes the
   shared label if the sites accept a common pattern only when their labels are equal.
2. Three wires of dimension 3 share six labels in this way. More generally, a
   progression-free subset `B` of a finite abelian group `G` gives a network with
   `|G| · |B|` labels.
3. The product grouped by site multiplies numbers of labels and adds costs. Cutting
   a long message into blocks therefore nearly keeps the rate of one block.

Wires are listed in the manuscript's order `AB`, `AC`, `BC`. A dimension is a natural
number, and a network with these dimensions uses the wire values `Fin d`. Chapter 1's
definitions `contract` and `sharedLabel` are used unchanged.

Three modules continue this one. `ATG.Tensor.ManyCopies.SphereSets` constructs large
progression-free sets, `ATG.Tensor.ManyCopies.TriangleRate` shows that the rate tends to
`3/2`, and `ATG.Tensor.ManyCopies.NeverAttained` shows that it never equals `3/2`.

## Sources

No upstream code is copied. The module was compared with openai/math (Apache-2.0) at
revision `25d68c071b4859f800ddbe07a3d51f37830104d2`:

* `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Triangle.lean` (`Triple.pull`)
  uses the same pattern `(g, g + b, g + 2b)` for whole numbers and wires with `3n` values. Here
  `g` and `b` lie in a finite abelian group and the wires have `|G|` values.
* `TriangleAPDiagonal.lean` and `TriangleAPComparison.lean`, both in
  `lean/OAI/LinearAlgebra/SpectralBooks/`, reach the shared label through a
  degeneration, which is not an exact network.
-/

open scoped BigOperators

namespace ATG.Tensor.ManyCopies

open ATG.Tensor.ExactNetwork

/-! ## Networks with given dimensions, least cost and rate -/

section LeastCost

/-- Some network over `K` with wire dimensions `dAB`, `dAC`, `dBC` realizes the
shared label with `q` values. -/
def Realizes (K : Type) [Field K] (q dAB dAC dBC : ℕ) : Prop :=
  ∃ (a : Matrix (Fin q) (Fin dAB × Fin dAC) K) (b : Matrix (Fin q) (Fin dAB × Fin dBC) K)
    (c : Matrix (Fin q) (Fin dAC × Fin dBC) K), contract a b c = sharedLabel q

/-- The cost of a network whose three sides have length one. -/
noncomputable def cost (dAB dAC dBC : ℕ) : ℝ :=
  Real.logb 2 dAB + Real.logb 2 dAC + Real.logb 2 dBC

/-- The least cost `κ(q)` of a network over `K` for `q` labels. It is defined as an
infimum; `leastCost_isLeast` shows that the minimum exists for `q ≥ 1`. -/
noncomputable def leastCost (K : Type) [Field K] (q : ℕ) : ℝ :=
  sInf {r | ∃ dAB dAC dBC, Realizes K q dAB dAC dBC ∧ r = cost dAB dAC dBC}

/-- The rate `ρ(q) = κ(q) / log₂ q`, the cost per bit. It is meant for `q ≥ 2`. -/
noncomputable def rate (K : Type) [Field K] (q : ℕ) : ℝ :=
  leastCost K q / Real.logb 2 q

variable {K : Type} [Field K] {q dAB dAC dBC : ℕ}

/-- The three cut bounds of chapter 1, for a network with given dimensions. -/
theorem Realizes.cut_bounds (h : Realizes K q dAB dAC dBC) :
    q ≤ dAB * dAC ∧ q ≤ dAB * dBC ∧ q ≤ dAC * dBC := by
  obtain ⟨a, b, c, h⟩ := h
  exact ⟨by simpa using sharedLabel_cut_bound_A h, by simpa using sharedLabel_cut_bound_B h,
    by simpa using sharedLabel_cut_bound_C h⟩

/-- A network for at least one label has no wire of dimension zero. -/
theorem Realizes.pos (h : Realizes K q dAB dAC dBC) (hq : 1 ≤ q) :
    0 < dAB ∧ 0 < dAC ∧ 0 < dBC := by
  obtain ⟨hA, hB, _⟩ := h.cut_bounds
  exact ⟨Nat.pos_of_mul_pos_right (hq.trans hA), Nat.pos_of_mul_pos_left (hq.trans hA),
    Nat.pos_of_mul_pos_left (hq.trans hB)⟩

/-- The cost bound of chapter 1, for a network with given dimensions. -/
theorem Realizes.cost_ge (h : Realizes K q dAB dAC dBC) (hq : 1 ≤ q) :
    3 / 2 * Real.logb 2 q ≤ cost dAB dAC dBC := by
  obtain ⟨a, b, c, h⟩ := h
  have bound := sharedLabel_cost_lower_bound hq h
  simp only [Fintype.card_fin] at bound
  unfold cost
  linarith

/-- The path network of chapter 1 uses the wires `AB` and `BC`. -/
theorem path_realizes (K : Type) [Field K] (q : ℕ) : Realizes K q q 1 q :=
  ⟨pathMapA q, pathMapB q, pathMapC q, pathNetwork_realizes q⟩

theorem path_cost (q : ℕ) : cost q 1 q = 2 * Real.logb 2 q := by
  simp [cost, two_mul]

/-- For positive dimensions, the cost is the logarithm of their product. -/
theorem cost_eq_logb (hAB : 0 < dAB) (hAC : 0 < dAC) (hBC : 0 < dBC) :
    cost dAB dAC dBC = Real.logb 2 ((dAB * dAC * dBC : ℕ) : ℝ) := by
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
  rfl

/-- **The minimum exists.** The path is one network for `q` labels, and only finitely
many triples of positive dimensions have a product no larger than the path's. A
cheapest network among these is cheapest among all. -/
theorem leastCost_isLeast (K : Type) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    IsLeast {r | ∃ dAB dAC dBC, Realizes K q dAB dAC dBC ∧ r = cost dAB dAC dBC}
      (leastCost K q) := by
  let small : Set (ℕ × ℕ × ℕ) :=
    {d | Realizes K q d.1 d.2.1 d.2.2 ∧ d.1 * d.2.1 * d.2.2 ≤ q * 1 * q}
  have finite : small.Finite := by
    refine (Set.finite_Iic ((q * 1 * q, q * 1 * q, q * 1 * q) : ℕ × ℕ × ℕ)).subset ?_
    rintro ⟨x, y, z⟩ ⟨h, hle⟩
    obtain ⟨hx, hy, hz⟩ := h.pos hq
    dsimp only at hx hy hz hle
    refine ⟨?_, ?_, ?_⟩ <;> refine le_trans ?_ hle <;> dsimp only
    · rw [mul_assoc]; exact Nat.le_mul_of_pos_right x (Nat.mul_pos hy hz)
    · rw [mul_comm x y, mul_assoc]; exact Nat.le_mul_of_pos_right y (Nat.mul_pos hx hz)
    · exact Nat.le_mul_of_pos_left z (Nat.mul_pos hx hy)
  have path_mem : (q, 1, q) ∈ small := ⟨path_realizes K q, le_rfl⟩
  obtain ⟨⟨x, y, z⟩, ⟨h, _⟩, least⟩ :=
    Set.exists_min_image small (fun d => cost d.1 d.2.1 d.2.2) finite ⟨_, path_mem⟩
  have isLeast : IsLeast {r | ∃ dAB dAC dBC, Realizes K q dAB dAC dBC ∧ r = cost dAB dAC dBC}
      (cost x y z) := by
    refine ⟨⟨x, y, z, h, rfl⟩, ?_⟩
    rintro _ ⟨x', y', z', h', rfl⟩
    by_cases hle : x' * y' * z' ≤ q * 1 * q
    · exact least (x', y', z') ⟨h', hle⟩
    -- A network with a larger product costs more than the path.
    · refine (least _ path_mem).trans ?_
      obtain ⟨hx, hy, hz⟩ := h'.pos hq
      dsimp only
      rw [cost_eq_logb hq one_pos hq, cost_eq_logb hx hy hz]
      refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast (not_le.mp hle).le)
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hq one_pos) hq
  have value : leastCost K q = cost x y z := isLeast.csInf_eq
  rwa [value]

/-- Every network costs at least the least cost. -/
theorem leastCost_le (h : Realizes K q dAB dAC dBC) (hq : 1 ≤ q) :
    leastCost K q ≤ cost dAB dAC dBC :=
  (leastCost_isLeast K hq).2 ⟨_, _, _, h, rfl⟩

/-- Some network attains the least cost. -/
theorem exists_cheapest (K : Type) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    ∃ dAB dAC dBC, Realizes K q dAB dAC dBC ∧ leastCost K q = cost dAB dAC dBC :=
  (leastCost_isLeast K hq).1

theorem logb_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < Real.logb 2 q :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hq)

theorem leastCost_eq_rate_mul (K : Type) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    leastCost K q = rate K q * Real.logb 2 q :=
  (div_mul_cancel₀ _ (logb_pos_of_two_le hq).ne').symm

/-- **Range of the rate.** The cost bound gives `3/2` and the path gives `2`. -/
theorem rate_range (K : Type) [Field K] {q : ℕ} (hq : 2 ≤ q) :
    3 / 2 ≤ rate K q ∧ rate K q ≤ 2 := by
  have one_le : 1 ≤ q := by omega
  constructor
  · rw [rate, le_div_iff₀ (logb_pos_of_two_le hq)]
    obtain ⟨_, _, _, h, value⟩ := exists_cheapest K one_le
    exact value ▸ h.cost_ge one_le
  · rw [rate, div_le_iff₀ (logb_pos_of_two_le hq), ← path_cost]
    exact leastCost_le (path_realizes K q) one_le

end LeastCost

/-! ## Renaming labels and wire values -/

section Renaming

variable {K : Type} [Field K] {L AB AC BC : Type}

/-- Renaming the wire values does not change a contraction, and renaming the labels
at the sites renames its indices. Only the wire renamings must be bijective. -/
theorem contract_rename {A B C A' B' C' AB' AC' BC' : Type} [Fintype AB] [Fintype AC]
    [Fintype BC] [Fintype AB'] [Fintype AC'] [Fintype BC']
    (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K) (c : Matrix C (AC × BC) K)
    (f : A' → A) (g : B' → B) (h : C' → C) (x : AB' ≃ AB) (y : AC' ≃ AC) (z : BC' ≃ BC)
    (i : A') (j : B') (k : C') :
    contract (a.submatrix f (Prod.map x y)) (b.submatrix g (Prod.map x z))
      (c.submatrix h (Prod.map y z)) i j k = contract a b c (f i) (g j) (h k) := by
  simp only [contract, Matrix.submatrix_apply, Prod.map_apply]
  rw [← Equiv.sum_comp x]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Equiv.sum_comp y]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Equiv.sum_comp z]

/-- A network may use any finite sets as labels and wire values. Numbering their
members gives a network with the corresponding dimensions. -/
theorem realizes_of_labels [Fintype L] [DecidableEq L] [Fintype AB] [Fintype AC] [Fintype BC]
    (a : Matrix L (AB × AC) K) (b : Matrix L (AB × BC) K) (c : Matrix L (AC × BC) K)
    (h : ∀ i j k, contract a b c i j k = if i = j ∧ j = k then 1 else 0) :
    Realizes K (Fintype.card L) (Fintype.card AB) (Fintype.card AC) (Fintype.card BC) := by
  let l := (Fintype.equivFin L).symm
  let x := (Fintype.equivFin AB).symm
  let y := (Fintype.equivFin AC).symm
  let z := (Fintype.equivFin BC).symm
  refine ⟨a.submatrix l (Prod.map x y), b.submatrix l (Prod.map x z),
    c.submatrix l (Prod.map y z), ?_⟩
  funext i j k
  rw [contract_rename, h]
  simp only [sharedLabel, l.injective.eq_iff]

end Renaming

/-! ## Networks read from a table

A table gives each label `l` a pattern `(x l, y l, z l)` of wire values. A site's
matrix has the entry `1` where the label and its two wire values agree with the table.
-/

section Table

variable {K : Type} [Field K] {L AB AC BC : Type}

/-- The matrix of a site that sees the pair `pair l` when the label is `l`. -/
def acceptMap {X Y : Type} [DecidableEq X] [DecidableEq Y] (pair : L → X × Y) :
    Matrix L (X × Y) K :=
  fun l seen => if seen = pair l then 1 else 0

variable [Fintype AB] [Fintype AC] [Fintype BC] [DecidableEq AB] [DecidableEq AC]
  [DecidableEq BC]

/-- A coefficient counts the patterns accepted by the three given labels. There is
one when the labels agree about every wire, and none otherwise. -/
theorem contract_accept (x : L → AB) (y : L → AC) (z : L → BC) (i j k : L) :
    contract (acceptMap (K := K) fun l => (x l, y l)) (acceptMap fun l => (x l, z l))
        (acceptMap fun l => (y l, z l)) i j k =
      if x i = x j ∧ y i = y k ∧ z j = z k then 1 else 0 := by
  have term : ∀ (s : AB) (t : AC) (u : BC),
      acceptMap (K := K) (fun l => (x l, y l)) i (s, t) *
          acceptMap (fun l => (x l, z l)) j (s, u) * acceptMap (fun l => (y l, z l)) k (t, u) =
        if s = x i then if t = y i then if u = z j then
          if x i = x j ∧ y i = y k ∧ z j = z k then 1 else 0 else 0 else 0 else 0 := by
    intro s t u
    simp only [acceptMap, Prod.mk.injEq]
    split_ifs <;> simp_all
  simp only [contract, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

variable [Fintype L] [DecidableEq L]

/-- If the three sites accept a common pattern only with equal labels, then the
network read from the table realizes the shared label. -/
theorem table_realizes (K : Type) [Field K] (x : L → AB) (y : L → AC) (z : L → BC)
    (agree : ∀ i j k, x i = x j → y i = y k → z j = z k → i = j ∧ j = k) :
    Realizes K (Fintype.card L) (Fintype.card AB) (Fintype.card AC) (Fintype.card BC) := by
  refine realizes_of_labels _ _ _ fun i j k => (contract_accept x y z i j k).trans ?_
  refine if_congr ⟨fun ⟨hx, hy, hz⟩ => agree i j k hx hy hz, ?_⟩ rfl rfl
  rintro ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

end Table

/-! ## Six labels on three wires of dimension three -/

section SixLabels

/-- The row `x` of the table, on the wire `AB`. Label `l` here is label `l + 1` of the
manuscript. -/
def sixX : Fin 6 → ZMod 3 := ![0, 1, 2, 0, 1, 2]

/-- The row `y` of the table, on the wire `AC`. -/
def sixY : Fin 6 → ZMod 3 := ![0, 1, 2, 1, 2, 0]

/-- The row `z` of the table, on the wire `BC`. -/
def sixZ : Fin 6 → ZMod 3 := ![0, 1, 2, 2, 0, 1]

/-- The pairs in the list of `A` are those with `y - x ∈ {0, 1}`. -/
theorem six_list_A : ∀ x y : ZMod 3,
    (∃ l, sixX l = x ∧ sixY l = y) ↔ y - x = 0 ∨ y - x = 1 := by decide

/-- The pairs in the list of `B` are those with `z - x ∈ {0, 2}`. -/
theorem six_list_B : ∀ x z : ZMod 3,
    (∃ l, sixX l = x ∧ sixZ l = z) ↔ z - x = 0 ∨ z - x = 2 := by decide

/-- The pairs in the list of `C` are those with `z - y ∈ {0, 1}`. -/
theorem six_list_C : ∀ y z : ZMod 3,
    (∃ l, sixY l = y ∧ sixZ l = z) ↔ z - y = 0 ∨ z - y = 1 := by decide

/-- Different members of `{0, 1}` add up to `1`, which `B` rejects. -/
theorem six_differences : ∀ u v : ZMod 3, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) →
    (u + v = 0 ∨ u + v = 2) → u = v := by decide

/-- The patterns `(x, x, x)` and `(x, x + 1, x + 2)` are the columns of the table. -/
theorem six_columns : ∀ x u : ZMod 3, (u = 0 ∨ u = 1) →
    ∃ l, sixX l = x ∧ sixY l = x + u ∧ sixZ l = x + u + u := by decide

/-- The pairs seen by each site are all different, so it can recover its label. -/
theorem six_pairs_injective :
    (∀ i l, sixX i = sixX l → sixY i = sixY l → i = l) ∧
      (∀ j l, sixX j = sixX l → sixZ j = sixZ l → j = l) ∧
      (∀ k l, sixY k = sixY l → sixZ k = sixZ l → k = l) := by decide

/-- A pattern accepted by all three sites is a column of the table, and each site reads
the label of that column. -/
theorem six_agree (i j k : Fin 6) (hx : sixX i = sixX j) (hy : sixY i = sixY k)
    (hz : sixZ j = sixZ k) : i = j ∧ j = k := by
  have hA := (six_list_A (sixX i) (sixY i)).mp ⟨i, rfl, rfl⟩
  have hB := (six_list_B (sixX i) (sixZ j)).mp ⟨j, hx.symm, rfl⟩
  have hC := (six_list_C (sixY i) (sixZ j)).mp ⟨k, hy.symm, hz.symm⟩
  have sum : sixY i - sixX i + (sixZ j - sixY i) = sixZ j - sixX i := by ring
  have equal := six_differences _ _ hA hC (sum ▸ hB)
  obtain ⟨l, lx, ly, lz⟩ := six_columns (sixX i) (sixY i - sixX i) hA
  have ly' : sixY l = sixY i := by rw [ly]; ring
  have lz' : sixZ l = sixZ j := by
    rw [lz]
    nth_rewrite 2 [equal]
    ring
  obtain ⟨readA, readB, readC⟩ := six_pairs_injective
  have hi : i = l := readA i l lx.symm ly'.symm
  have hj : j = l := readB j l (hx.symm.trans lx.symm) lz'.symm
  have hk : k = l := readC k l (hy.symm.trans ly'.symm) (hz.symm.trans lz'.symm)
  exact ⟨hi.trans hj.symm, hj.trans hk.symm⟩

theorem six_labels_realizes (K : Type) [Field K] : Realizes K 6 3 3 3 := by
  simpa [ZMod.card] using table_realizes K sixX sixY sixZ six_agree

/-- An upper bound `log₂ x < n / m`, checked by comparing whole numbers. -/
theorem logb_lt_of_pow_lt {x n m : ℕ} (hx : 0 < x) (hm : 0 < m) (h : x ^ m < 2 ^ n) :
    Real.logb 2 x < n / m := by
  have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
    (show (x : ℝ) ^ m < 2 ^ n by exact_mod_cast h)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at logs
  rwa [lt_div_iff₀ (by exact_mod_cast hm), mul_comm]

/-- A lower bound `n / m < log₂ x`, checked by comparing whole numbers. -/
theorem lt_logb_of_lt_pow {x n m : ℕ} (hm : 0 < m) (h : 2 ^ n < x ^ m) :
    (n / m : ℝ) < Real.logb 2 x := by
  have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
    (show (2 : ℝ) ^ n < (x : ℝ) ^ m by exact_mod_cast h)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at logs
  rwa [div_lt_iff₀ (by exact_mod_cast hm), mul_comm]

/-- **Six labels.** Three wires of dimension `3` realize six labels at cost
`3 log₂ 3 < 4.76`. The path for six labels costs `2 log₂ 6 > 5.16`. -/
theorem six_labels (K : Type) [Field K] :
    Realizes K 6 3 3 3 ∧ cost 3 3 3 = 3 * Real.logb 2 3 ∧ 3 * Real.logb 2 3 < 4.76 ∧
      cost 6 1 6 = 2 * Real.logb 2 6 ∧ 5.16 < 2 * Real.logb 2 6 := by
  have h27 := logb_lt_of_pow_lt (x := 27) (n := 119) (m := 25) (by norm_num) (by norm_num)
    (by norm_num)
  have h36 := lt_logb_of_lt_pow (x := 36) (n := 129) (m := 25) (by norm_num) (by norm_num)
  have e27 : Real.logb 2 ((27 : ℕ) : ℝ) = 3 * Real.logb 2 3 := by
    rw [show ((27 : ℕ) : ℝ) = 3 ^ 3 by norm_num, Real.logb_pow]; norm_num
  have e36 : Real.logb 2 ((36 : ℕ) : ℝ) = 2 * Real.logb 2 6 := by
    rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.logb_pow]; norm_num
  rw [e27] at h27
  rw [e36] at h36
  refine ⟨six_labels_realizes K, ?_, ?_, by simpa using path_cost 6, ?_⟩
  · simp only [cost, Nat.cast_ofNat]; ring
  · norm_num at h27 ⊢; exact h27
  · norm_num at h36 ⊢; exact h36

/-- The six-label network gives `ρ(6) ≤ 3 log₂ 3 / log₂ 6 < 1.84`. -/
theorem six_labels_rate (K : Type) [Field K] :
    rate K 6 ≤ 3 * Real.logb 2 3 / Real.logb 2 6 ∧
      3 * Real.logb 2 3 / Real.logb 2 6 < 1.84 := by
  have positive : 0 < Real.logb 2 6 := by simpa using logb_pos_of_two_le (q := 6) (by norm_num)
  constructor
  · rw [rate, Nat.cast_ofNat, ← (six_labels K).2.1]
    exact div_le_div_of_nonneg_right (leastCost_le (six_labels_realizes K) (by norm_num))
      positive.le
  -- After clearing the logarithms the claim is `3 ^ 75 < 6 ^ 46`.
  · have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
      (show (3 : ℝ) ^ 75 < 6 ^ 46 by norm_num)
    rw [Real.logb_pow, Real.logb_pow] at logs
    rw [div_lt_iff₀ positive]
    norm_num at logs ⊢
    linarith

end SixLabels

/-! ## Networks from progression-free sets -/

section Progression

variable {G : Type} [AddCommGroup G]

/-- A set `B` is progression-free if `u + v = 2w` with `u, v, w ∈ B` happens only when
`u = v = w`. -/
def ProgressionFree (B : Finset G) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, u + v = 2 • w → u = v ∧ v = w

/-- This is Mathlib's `ThreeAPFree`, which asks only for `u = w`. The equation
`w + v = 2w` then gives `v = w`. -/
theorem progressionFree_iff_threeAPFree (B : Finset G) :
    ProgressionFree B ↔ ThreeAPFree (B : Set G) := by
  constructor
  · intro h u hu w hw v hv huv
    obtain ⟨huv', hvw⟩ := h u hu v hv w hw (by rw [huv, two_nsmul])
    exact huv'.trans hvw
  · intro h u hu v hv w hw huv
    rw [two_nsmul] at huv
    have huw : u = w := h hu hw hv huv
    subst huw
    have hvu : v = u := add_left_cancel huv
    exact ⟨hvu.symm, hvu⟩

variable [Fintype G] [DecidableEq G] {B : Finset G}

omit [Fintype G] [DecidableEq G] in
/-- The label `(g, b)` stands for the pattern `(g, g + b, g + 2b)`. If the sites `A`, `B`,
`C` accept one pattern with the labels `i`, `j`, `k`, these labels agree. -/
theorem progression_agree (hB : ProgressionFree B) (i j k : G × B)
    (hx : i.1 = j.1) (hy : i.1 + i.2 = k.1 + k.2)
    (hz : j.1 + 2 • (j.2 : G) = k.1 + 2 • (k.2 : G)) : i = j ∧ j = k := by
  obtain ⟨g, b, hb⟩ := i
  obtain ⟨g', b', hb'⟩ := j
  obtain ⟨g'', b'', hb''⟩ := k
  dsimp only at hx hy hz
  subst hx
  -- `(y - x) + (z - y) = z - x`, where the differences are `b`, `b''` and `2b'`.
  have sum : b + b'' = 2 • b' := by
    have step : g + (b + b'') = g + 2 • b' := by
      calc g + (b + b'') = (g + b) + b'' := by abel
        _ = g'' + 2 • b'' := by rw [hy]; abel
        _ = g + 2 • b' := hz.symm
    exact add_left_cancel step
  obtain ⟨h₁, h₂⟩ := hB b hb b'' hb'' b' hb' sum
  subst h₂
  subst h₁
  have hg : g = g'' := add_right_cancel hy
  subst hg
  exact ⟨rfl, rfl⟩

/-- **Networks from progression-free sets.** Over every field, a progression-free subset
`B` of a finite abelian group `G` gives a network with three wires of dimension `|G|`
that realizes `|G| · |B|` labels. -/
theorem progression_network (K : Type) [Field K] (hB : ProgressionFree B) :
    Realizes K (Fintype.card G * B.card) (Fintype.card G) (Fintype.card G)
      (Fintype.card G) := by
  have network := table_realizes K (fun l : G × B => l.1) (fun l => l.1 + (l.2 : G))
    (fun l => l.1 + 2 • (l.2 : G)) (progression_agree hB)
  simpa using network

/-- The network costs `3 log₂ |G|` and carries `log₂ |G| + log₂ |B|` bits. -/
theorem progression_rate (K : Type) [Field K] (hG : 2 ≤ Fintype.card G) (hB : ProgressionFree B)
    (nonempty : B.Nonempty) :
    rate K (Fintype.card G * B.card) ≤
      3 * Real.logb 2 (Fintype.card G) /
        (Real.logb 2 (Fintype.card G) + Real.logb 2 B.card) := by
  have hB' : 0 < B.card := nonempty.card_pos
  have labels : 2 ≤ Fintype.card G * B.card := hG.trans (Nat.le_mul_of_pos_right _ hB')
  have bits : Real.logb 2 ((Fintype.card G * B.card : ℕ) : ℝ) =
      Real.logb 2 (Fintype.card G) + Real.logb 2 B.card := by
    push_cast
    exact Real.logb_mul (by positivity) (by positivity)
  rw [rate, bits]
  refine div_le_div_of_nonneg_right ?_ (bits ▸ (logb_pos_of_two_le labels).le)
  refine (leastCost_le (progression_network K hB) (by omega)).trans_eq ?_
  unfold cost
  ring

end Progression

/-! ## Working on several copies -/

section Product

variable {K : Type} [Field K] {A B C A' B' C' : Type}

/-- The product `S ⊠ T` grouped by site: each site has a pair of indices, one from each
tensor, and the coefficients are multiplied. -/
def siteProduct (S : A → B → C → K) (T : A' → B' → C' → K) :
    A × A' → B × B' → C × C' → K :=
  fun i j k => S i.1 j.1 k.1 * T i.2 j.2 k.2

/-- The product of `N` copies of `T`, grouped by site. A site has one index from each
copy. -/
def sitePower (T : A → B → C → K) (N : ℕ) : (Fin N → A) → (Fin N → B) → (Fin N → C) → K :=
  fun i j k => ∏ t, T (i t) (j t) (k t)

/-- One more copy is one more product grouped by site. -/
theorem sitePower_succ (T : A → B → C → K) (N : ℕ) (i : Fin (N + 1) → A)
    (j : Fin (N + 1) → B) (k : Fin (N + 1) → C) :
    sitePower T (N + 1) i j k =
      siteProduct T (sitePower T N) (i 0, Fin.tail i) (j 0, Fin.tail j) (k 0, Fin.tail k) :=
  Fin.prod_univ_succ _

/-- **Labels multiply.** After renaming pairs of labels as single labels, the product of
the shared labels with `p` and `q` values is the shared label with `pq` values. -/
theorem sharedLabel_product (p q : ℕ) (i j k : Fin p × Fin q) :
    siteProduct (sharedLabel (K := K) p) (sharedLabel q) i j k =
      sharedLabel (p * q) (finProdFinEquiv i) (finProdFinEquiv j) (finProdFinEquiv k) := by
  simp only [siteProduct, sharedLabel, finProdFinEquiv.injective.eq_iff, Prod.ext_iff]
  split_ifs <;> simp_all

variable {AB AC BC AB' AC' BC' : Type}

/-- Lay two sites on top of each other: a wire carries a pair of values, and the two
matrix entries are multiplied. -/
def layer {X Y X' Y' : Type} (a : Matrix A (X × Y) K) (a' : Matrix A' (X' × Y') K) :
    Matrix (A × A') ((X × X') × (Y × Y')) K :=
  fun i seen => a i.1 (seen.1.1, seen.2.1) * a' i.2 (seen.1.2, seen.2.2)

variable [Fintype AB] [Fintype AC] [Fintype BC] [Fintype AB'] [Fintype AC'] [Fintype BC']

/-- The sum over pairs of wire values is the product of the two separate sums. -/
theorem contract_layer (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) (a' : Matrix A' (AB' × AC') K) (b' : Matrix B' (AB' × BC') K)
    (c' : Matrix C' (AC' × BC') K) :
    contract (layer a a') (layer b b') (layer c c') =
      siteProduct (contract a b c) (contract a' b' c') := by
  funext i j k
  simp only [contract, siteProduct, layer, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- The logarithm of a product is the sum of the logarithms. -/
theorem cost_mul {x y z x' y' z' : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx' : 0 < x')
    (hy' : 0 < y') (hz' : 0 < z') :
    cost (x * x') (y * y') (z * z') = cost x y z + cost x' y' z' := by
  unfold cost
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)]
  ring

/-- **Costs add.** Two networks laid on top of each other contract to the product grouped
by site. The wire dimensions are multiplied, so the costs are added. The wires must be nonempty
for this, because Lean sets `log₂ 0 = 0`. The equation of tensors does not need it. -/
theorem contract_product [Nonempty AB] [Nonempty AC] [Nonempty BC] [Nonempty AB'] [Nonempty AC']
    [Nonempty BC'] (a : Matrix A (AB × AC) K) (b : Matrix B (AB × BC) K)
    (c : Matrix C (AC × BC) K) (a' : Matrix A' (AB' × AC') K) (b' : Matrix B' (AB' × BC') K)
    (c' : Matrix C' (AC' × BC') K) :
    contract (layer a a') (layer b b') (layer c c') =
        siteProduct (contract a b c) (contract a' b' c') ∧
      cost (Fintype.card (AB × AB')) (Fintype.card (AC × AC')) (Fintype.card (BC × BC')) =
        cost (Fintype.card AB) (Fintype.card AC) (Fintype.card BC) +
          cost (Fintype.card AB') (Fintype.card AC') (Fintype.card BC') := by
  refine ⟨contract_layer a b c a' b' c', ?_⟩
  simp only [Fintype.card_prod]
  exact cost_mul Fintype.card_pos Fintype.card_pos Fintype.card_pos Fintype.card_pos
    Fintype.card_pos Fintype.card_pos

/-- Networks for `p` and for `q` labels give one for `pq` labels. -/
theorem Realizes.mul {p q x y z x' y' z' : ℕ} (h : Realizes K p x y z)
    (h' : Realizes K q x' y' z') : Realizes K (p * q) (x * x') (y * y') (z * z') := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  have network := realizes_of_labels (layer a a') (layer b b') (layer c c') fun i j k => by
    rw [contract_layer, h, h', sharedLabel_product]
    simp only [sharedLabel, finProdFinEquiv.injective.eq_iff]
  simpa using network

end Product

/-! ## Repeating a block -/

section Repeat

/-- In the language of chapter 2, the shared label with `p` values is a restriction of the
one with `q ≥ p` values. Each local map forgets the coordinates of the extra labels. -/
theorem sharedLabel_restriction (K : Type*) [Field K] {p q : ℕ} (hpq : p ≤ q) :
    LocalMaps.restriction (LocalMaps.sharedLabelTensor K p) (LocalMaps.sharedLabelTensor K q) := by
  refine ⟨fun _ => LinearMap.funLeft K K (Fin.castLE hpq), ?_⟩
  rw [LocalMaps.shared_label_image_sum]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [Fin.sum_univ_add, LocalMaps.sharedLabelTensor]
  have extra : ∀ l : Fin r, PiTensorProduct.tprod K (fun _ : Fin 3 =>
      LinearMap.funLeft K K (Fin.castLE hpq) (Pi.single (Fin.natAdd p l) 1)) = 0 := by
    intro l
    refine (PiTensorProduct.tprod K).map_coord_zero 0 ?_
    ext t
    have different : Fin.castLE hpq t ≠ Fin.natAdd p l := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [LinearMap.funLeft_apply, different]
  have kept : ∀ l : Fin p, LinearMap.funLeft K K (Fin.castLE hpq)
      (Pi.single (Fin.castAdd r l) 1) = (Pi.single l 1 : Fin p → K) := by
    intro l
    ext t
    simp [LinearMap.funLeft_apply, Pi.single_apply, Fin.ext_iff]
  simp only [extra, kept, Finset.sum_const_zero, add_zero]

variable {K : Type} [Field K]

/-- Deleting the rows of the extra labels keeps exactly the coefficients of the smaller
shared label. The wires do not change. -/
theorem Realizes.mono {p q x y z : ℕ} (h : Realizes K q x y z) (hpq : p ≤ q) :
    Realizes K p x y z := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨a.submatrix (Fin.castLE hpq) id, b.submatrix (Fin.castLE hpq) id,
    c.submatrix (Fin.castLE hpq) id, ?_⟩
  funext i j k
  change contract a b c (Fin.castLE hpq i) (Fin.castLE hpq j) (Fin.castLE hpq k) = _
  rw [h]
  simp only [sharedLabel, (Fin.castLE_injective hpq).eq_iff]

/-- **Fewer labels cost no more.** -/
theorem leastCost_mono (K : Type) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    leastCost K p ≤ leastCost K q := by
  obtain ⟨_, _, _, h, value⟩ := exists_cheapest K (hp.trans hpq)
  rw [value]
  exact leastCost_le (h.mono hpq) hp

/-- A cheapest network for `p` labels on top of a cheapest one for `q` labels. -/
theorem leastCost_mul_le (K : Type) [Field K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    leastCost K (p * q) ≤ leastCost K p + leastCost K q := by
  obtain ⟨_, _, _, h, value⟩ := exists_cheapest K hp
  obtain ⟨_, _, _, h', value'⟩ := exists_cheapest K hq
  obtain ⟨hx, hy, hz⟩ := h.pos hp
  obtain ⟨hx', hy', hz'⟩ := h'.pos hq
  rw [value, value', ← cost_mul hx hy hz hx' hy' hz']
  exact leastCost_le (h.mul h') (Nat.mul_pos hp hq)

/-- `N ≥ 1` copies of a block cost at most `N` times as much as one. -/
theorem leastCost_pow_le (K : Type) [Field K] {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    leastCost K (p ^ N) ≤ N * leastCost K p := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N _ ih =>
    rw [pow_succ]
    refine (leastCost_mul_le K (Nat.one_le_pow _ _ hp) hp).trans ?_
    push_cast
    linarith

/-- **Repeating a block.** Take the least `N` with `q ≤ p ^ N`. Then `N` copies of a
cheapest network for `p` labels are enough, and `N < 1 + log₂ q / log₂ p`. -/
theorem rate_le_of_block (K : Type) [Field K] {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    rate K q ≤ rate K p * (1 + Real.logb 2 p / Real.logb 2 q) := by
  have logp := logb_pos_of_two_le hp
  have logq := logb_pos_of_two_le hq
  -- `Nat.clog p q` is the least whole number `N` with `q ≤ p ^ N`.
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.clog p q := ⟨_, rfl⟩
  have enough : q ≤ p ^ N := hN ▸ Nat.le_pow_clog hp q
  have one_le : 1 ≤ N := hN ▸ Nat.clog_pos hp hq
  have fewer : p ^ (N - 1) < q := hN ▸ Nat.pow_pred_clog_lt_self hp hq
  have copies : (N : ℝ) * Real.logb 2 p < Real.logb 2 p + Real.logb 2 q := by
    have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
      (show (p : ℝ) ^ (N - 1) < q by exact_mod_cast fewer)
    rw [Real.logb_pow, Nat.cast_sub one_le, Nat.cast_one] at logs
    linarith
  have rate_nonneg : 0 ≤ rate K p := le_trans (by norm_num) (rate_range K hp).1
  have total : leastCost K q ≤ rate K p * (Real.logb 2 p + Real.logb 2 q) :=
    calc leastCost K q ≤ leastCost K (p ^ N) := leastCost_mono K (by omega) enough
      _ ≤ N * leastCost K p := leastCost_pow_le K (by omega) one_le
      _ = rate K p * (N * Real.logb 2 p) := by rw [leastCost_eq_rate_mul K hp]; ring
      _ ≤ rate K p * (Real.logb 2 p + Real.logb 2 q) :=
          mul_le_mul_of_nonneg_left copies.le rate_nonneg
  calc rate K q ≤ rate K p * (Real.logb 2 p + Real.logb 2 q) / Real.logb 2 q :=
        div_le_div_of_nonneg_right total logq.le
    _ = rate K p * (1 + Real.logb 2 p / Real.logb 2 q) := by
        field_simp
        ring

/-- **Blocks of six labels.** The rate is below `1.85` for every sufficiently large `q`. The
proof takes `q ≥ 6 ^ 184`, because `1.84 · (1 + 1/184) = 1.85`. -/
theorem six_label_blocks (K : Type) [Field K] : ∃ Q : ℕ, ∀ q ≥ Q, rate K q < 1.85 := by
  refine ⟨6 ^ 184, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := le_trans (by norm_num) hq
  have log6 : 0 < Real.logb 2 ((6 : ℕ) : ℝ) := logb_pos_of_two_le (by norm_num)
  have logq := logb_pos_of_two_le hq2
  have long : 184 * Real.logb 2 ((6 : ℕ) : ℝ) ≤ Real.logb 2 q := by
    have logs := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show ((6 : ℕ) : ℝ) ^ 184 ≤ q by exact_mod_cast hq)
    rwa [Real.logb_pow, Nat.cast_ofNat] at logs
  have price : Real.logb 2 ((6 : ℕ) : ℝ) / Real.logb 2 q ≤ 1 / 184 := by
    rw [div_le_div_iff₀ logq (by norm_num)]
    linarith
  have block : rate K 6 < 1.84 := (six_labels_rate K).1.trans_lt (six_labels_rate K).2
  calc rate K q ≤ rate K 6 * (1 + Real.logb 2 ((6 : ℕ) : ℝ) / Real.logb 2 q) :=
        rate_le_of_block K (by norm_num) hq2
    _ < 1.84 * (1 + Real.logb 2 ((6 : ℕ) : ℝ) / Real.logb 2 q) :=
        mul_lt_mul_of_pos_right block (by positivity)
    _ ≤ 1.84 * (1 + 1 / 184) := by linarith
    _ = 1.85 := by norm_num

end Repeat

end ATG.Tensor.ManyCopies
