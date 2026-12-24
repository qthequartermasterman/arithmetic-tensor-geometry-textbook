import ATG.Exercises.ExactNetwork
import ATG.Tensor.ManyCopies.NeverAttained
import ATG.Tensor.ManyCopies.TriangleRate

/-!
# Exercise solutions for chapter 4, "Many copies"

Each theorem states an exercise, or one of its parts, and its proof follows the written
solution. The exercises come in the order of the book. No exercise requires a reader to
use Lean.

The labels 1 to 6 of the six-label network are 0 to 5 here, as in `ATG.Tensor.ManyCopies`.
-/

open scoped BigOperators
open Filter Topology

namespace ATG.Exercises.ManyCopies

open ATG.Tensor.ExactNetwork ATG.Tensor.ManyCopies

variable (K : Type) [Field K]

/-! ## Can the third cable help? -/

section ThirdCable

omit [Field K] in
/-- **Reading the table.** Site `A` sees `x = 2` and `y = 0`, so it reads label 6, which is
`5` here. If all sites accept, their labels agree, so `B` sees `(2, 1)` and `C` sees `(0, 1)`. -/
theorem read_six_labels (i j k : Fin 6) (hx : sixX i = 2) (hy : sixY i = 0)
    (hB : sixX i = sixX j) (hC : sixY i = sixY k) (hz : sixZ j = sixZ k) :
    i = 5 ∧ (sixX j = 2 ∧ sixZ j = 1) ∧ (sixY k = 0 ∧ sixZ k = 1) := by
  -- The pattern has `y - x = 1`, and only one column has this pair.
  have read : i = 5 := six_pairs_injective.1 i 5 hx hy
  obtain ⟨rfl, rfl⟩ := six_agree i j k hB hC hz
  subst read
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Two blocks of six labels.** They share 36 labels on wires of dimension 9. The costs of
the network and of the path are twice those for one copy. -/
theorem two_six_blocks :
    Realizes K 36 9 9 9 ∧ cost 9 9 9 = 6 * Real.logb 2 3 ∧ 6 * Real.logb 2 3 < 9.52 ∧
      cost 36 1 36 = 2 * Real.logb 2 36 ∧ 10.33 < 2 * Real.logb 2 36 ∧
      cost 9 9 9 = 2 * cost 3 3 3 ∧ cost 36 1 36 = 2 * cost 6 1 6 := by
  obtain ⟨network, value, small, _, _⟩ := six_labels K
  have copies : cost 9 9 9 = 2 * cost 3 3 3 := by
    rw [two_mul]
    exact cost_mul (x := 3) (y := 3) (z := 3) (x' := 3) (y' := 3) (z' := 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have paths : cost 36 1 36 = 2 * cost 6 1 6 := by
    rw [two_mul]
    exact cost_mul (x := 6) (y := 1) (z := 6) (x' := 6) (y' := 1) (z' := 6) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have large := lt_logb_of_lt_pow (x := 36 ^ 2) (n := 31) (m := 3) (by norm_num) (by norm_num)
  refine ⟨network.mul network, by rw [copies, value]; ring, by linarith,
    by simpa using path_cost 36, ?_, copies, paths⟩
  rw [Nat.cast_pow, Real.logb_pow] at large
  norm_num at large ⊢
  linarith

/-- **A mixed block.** The six-label network and the path for two labels give wires of
dimensions `6`, `3`, `6` for twelve labels, which is cheaper than the path. -/
theorem mixed_blocks :
    Realizes K 12 6 3 6 ∧ cost 6 3 6 = Real.logb 2 108 ∧ Real.logb 2 108 < 6.76 ∧
      cost 12 1 12 = Real.logb 2 144 ∧ 7.16 < Real.logb 2 144 := by
  have small := logb_lt_of_pow_lt (x := 108) (n := 169) (m := 25) (by norm_num) (by norm_num)
    (by norm_num)
  have large := lt_logb_of_lt_pow (x := 144) (n := 179) (m := 25) (by norm_num) (by norm_num)
  refine ⟨(six_labels_realizes K).mul (path_realizes K 2), ?_, ?_, ?_, ?_⟩
  · rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · norm_num at small ⊢; exact small
  · rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · norm_num at large ⊢; exact large

/-- **A set with a progression.** For `B = {0, 1, 2}` modulo 3, the sites accept the pattern
`(0, 0, 2)` with the labels `(0, 0)`, `(0, 1)` and `(1, 2)`. These are different, but the
coefficient of the contraction is `1`. -/
theorem bad_difference_set :
    let i : ZMod 3 × ZMod 3 := (0, 0)
    let j : ZMod 3 × ZMod 3 := (0, 1)
    let k : ZMod 3 × ZMod 3 := (1, 2)
    (i.1, i.1 + i.2) = (0, 0) ∧ (j.1, j.1 + 2 • j.2) = (0, 2) ∧
      (k.1 + k.2, k.1 + 2 • k.2) = (0, 2) ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      contract (acceptMap (K := K) fun l : ZMod 3 × ZMod 3 => (l.1, l.1 + l.2))
        (acceptMap fun l => (l.1, l.1 + 2 • l.2))
        (acceptMap fun l => (l.1 + l.2, l.1 + 2 • l.2)) i j k = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [contract_accept (fun l : ZMod 3 × ZMod 3 => l.1) (fun l => l.1 + l.2)
    (fun l => l.1 + 2 • l.2)]
  exact ite_eq_left (by decide)

omit [Field K] in
/-- **Modulo 2.** The equation `u + v = 2w` forces `u = v`, but it does not determine `w`. Site
`B` sees `z - x = 2b = 0`, so it cannot tell `(g, 0)` from `(g, 1)`. The other sites can. -/
theorem modulo_two :
    (∀ u v w : ZMod 2, u + v = 2 • w → u = v) ∧
      ¬ ProgressionFree (Finset.univ : Finset (ZMod 2)) ∧
      (∀ g : ZMod 2, (g, g + 2 • (0 : ZMod 2)) = (g, g + 2 • (1 : ZMod 2))) ∧
      (Function.Injective fun l : ZMod 2 × ZMod 2 => (l.1, l.1 + l.2)) ∧
      Function.Injective fun l : ZMod 2 × ZMod 2 => (l.1 + l.2, l.1 + 2 • l.2) := by
  refine ⟨by decide, fun free => ?_, by decide, by decide, by decide⟩
  -- `0 + 0 = 2 · 1`.
  exact absurd (free 0 (Finset.mem_univ _) 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    (by decide)).2 (by decide)

omit [Field K] in
/-- **The whole group.** For `g ≠ 0`, the members `w + g` and `w - g` average to `w`. -/
theorem whole_group {G : Type} [AddCommGroup G] [Fintype G] [Nontrivial G] :
    ¬ ProgressionFree (Finset.univ : Finset G) := by
  intro free
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  let w : G := 0
  obtain ⟨huv, hvw⟩ := free (w + g) (Finset.mem_univ _) (w - g) (Finset.mem_univ _) w
    (Finset.mem_univ _) (by rw [two_nsmul]; abel)
  exact hg (add_eq_left.mp (huv.trans hvw))

/-- **Modulo 7.** Division by `2` is multiplication by `4`, and no average of two different
members of `{0, 1, 3}` is a member. The network shares 21 labels and beats the path. -/
theorem modulo_seven :
    ProgressionFree ({0, 1, 3} : Finset (ZMod 7)) ∧ Realizes K 21 7 7 7 ∧
      cost 7 7 7 = Real.logb 2 343 ∧ cost 21 1 21 = Real.logb 2 441 ∧
      cost 7 7 7 < cost 21 1 21 := by
  have free : ProgressionFree ({0, 1, 3} : Finset (ZMod 7)) := by
    intro u hu v hv w hw h
    have average : w = 4 * (u + v) := by
      rw [h, nsmul_eq_mul, ← mul_assoc, show (4 * ((2 : ℕ) : ZMod 7)) = 1 by decide, one_mul]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    -- The averages of different members are `4`, `5` and `2`.
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
        | exact ⟨rfl, by rw [average]; decide⟩
        | (exfalso; revert hw; rw [average]; decide)
  have network := progression_network K free
  have count : ({0, 1, 3} : Finset (ZMod 7)).card = 3 := by decide
  rw [ZMod.card, count] at network
  have cheap : cost 7 7 7 = Real.logb 2 343 := by
    rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have path : cost 21 1 21 = Real.logb 2 441 := by
    rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  refine ⟨free, network, cheap, path, ?_⟩
  rw [cheap, path]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

omit [Field K] in
/-- Replacing every member `u` by `su + t` keeps a set progression-free if `s` has an
inverse `r`. -/
theorem progressionFree_affine {F : Type} [CommRing F] [DecidableEq F] {B : Finset F}
    (free : ProgressionFree B) {r s : F} (inverse : r * s = 1) (t : F) :
    ProgressionFree (B.image fun u => s * u + t) := by
  intro x hx y hy z hz h
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have back : u + v = 2 • w := by
    simp only [nsmul_eq_mul] at h ⊢
    linear_combination r * h - (u + v - (2 : ℕ) * w) * inverse
  obtain ⟨rfl, rfl⟩ := free u hu v hv w hw back
  exact ⟨rfl, rfl⟩

/-- **Modulo 5.** After an affine change a set with three members contains `0`, `1` and one of
`2`, `3`, `4`, and each case has a progression. A set with two members is progression-free. Its
network shares ten labels and costs `log₂ 125`, more than the path. -/
theorem modulo_five :
    (∀ B : Finset (ZMod 5), B.card = 3 → ¬ ProgressionFree B) ∧
      ∀ B : Finset (ZMod 5), B.card = 2 → ProgressionFree B ∧
        Realizes K 10 5 5 5 ∧ cost 5 5 5 = Real.logb 2 125 ∧
          cost 10 1 10 = Real.logb 2 100 ∧ cost 10 1 10 < cost 5 5 5 := by
  constructor
  · intro B three free
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp three
    have invertible : ∀ x : ZMod 5, x ≠ 0 → ∃ s, x * s = 1 := by decide
    obtain ⟨s, unit⟩ := invertible (b - a) (sub_ne_zero.mpr hab.symm)
    have moved := progressionFree_affine free unit (-(s * a))
    have zero : s * a + -(s * a) = 0 := by ring
    have one : s * b + -(s * a) = 1 := by rw [← unit]; ring
    obtain ⟨e, he⟩ : ∃ e, e = s * c + -(s * a) := ⟨_, rfl⟩
    have e0 : e ≠ 0 := by
      intro h
      refine hac ?_
      linear_combination (b - a) * (zero - he.symm.trans h) - (a - c) * unit
    have e1 : e ≠ 1 := by
      intro h
      refine hbc ?_
      linear_combination (b - a) * (one - he.symm.trans h) - (b - c) * unit
    simp only [Finset.image_insert, Finset.image_singleton, zero, one, ← he] at moved
    have cases : ∀ e : ZMod 5, e ≠ 0 → e ≠ 1 → e = 2 ∨ e = 3 ∨ e = 4 := by decide
    rcases cases e e0 e1 with rfl | rfl | rfl
    -- `0 + 2 = 2 · 1`, `0 + 1 = 2 · 3` and `1 + 4 = 2 · 0`.
    · exact absurd (moved 0 (by simp) 2 (by simp) 1 (by simp) (by decide)).1 (by decide)
    · exact absurd (moved 0 (by simp) 1 (by simp) 3 (by simp) (by decide)).1 (by decide)
    · exact absurd (moved 1 (by simp) 4 (by simp) 0 (by simp) (by decide)).1 (by decide)
  · intro B two
    have free : ProgressionFree B := by
      obtain ⟨a, b, different, rfl⟩ := Finset.card_eq_two.mp two
      -- `a + b = 2a` or `a + b = 2b` would give `a = b`, and so would `2a = 2b`.
      have pairs : ∀ a b : ZMod 5, a ≠ b →
          a + b ≠ 2 • a ∧ a + b ≠ 2 • b ∧ a + a ≠ 2 • b ∧ b + b ≠ 2 • a := by decide
      obtain ⟨h₁, h₂, h₃, h₄⟩ := pairs a b different
      intro u hu v hv w hw h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
        first
          | exact ⟨rfl, rfl⟩
          | exact absurd h ‹_›
          | exact absurd ((add_comm _ _).trans h) ‹_›
    have network := progression_network K free
    rw [ZMod.card, two] at network
    have dear : cost 5 5 5 = Real.logb 2 125 := by
      rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have path : cost 10 1 10 = Real.logb 2 100 := by
      rw [cost_eq_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
    refine ⟨free, network, dear, path, ?_⟩
    rw [dear, path]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- The vectors of length `k` whose entries modulo 3 are all `0` or `1`. -/
def zeroOne (k : ℕ) : Finset (Fin k → ZMod 3) := Fintype.piFinset fun _ => {0, 1}

/-- **Ternary digits.** In each position `u_t + v_t` is `0`, `1` or `2` and `2 w_t` is `0` or
`2`, so agreement modulo 3 forces `u_t = v_t = w_t`. The network has `6 ^ k` labels and wires
of dimension `3 ^ k`, like `k` copies of the six-label network, and `k` cancels in the bound. -/
theorem ternary_digits {k : ℕ} (hk : 1 ≤ k) :
    ProgressionFree (zeroOne k) ∧ Realizes K (6 ^ k) (3 ^ k) (3 ^ k) (3 ^ k) ∧
      rate K (6 ^ k) ≤ 3 * (k * Real.logb 2 3) / (k * Real.logb 2 3 + k) ∧
      3 * (k * Real.logb 2 3) / (k * Real.logb 2 3 + k) = 3 * Real.logb 2 3 / Real.logb 2 6 ∧
      3 * Real.logb 2 3 / Real.logb 2 6 < 1.84 := by
  have digit : ∀ u v w : ZMod 3, (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) → (w = 0 ∨ w = 1) →
      u + v = 2 • w → u = v ∧ v = w := by decide
  have free : ProgressionFree (zeroOne k) := by
    intro u hu v hv w hw h
    simp only [zeroOne, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    have position := fun t => digit _ _ _ (hu t) (hv t) (hw t) (congrFun h t)
    exact ⟨funext fun t => (position t).1, funext fun t => (position t).2⟩
  have group : Fintype.card (Fin k → ZMod 3) = 3 ^ k := by simp [ZMod.card]
  have members : (zeroOne k).card = 2 ^ k := by
    simp [zeroOne, Fintype.card_piFinset]
  have labels : 3 ^ k * 2 ^ k = 6 ^ k := by rw [← mul_pow]; norm_num
  have network := progression_network K free
  have bound := progression_rate K (G := Fin k → ZMod 3) (B := zeroOne k)
    (by rw [group]; calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk)
    free (Finset.card_pos.mp (by rw [members]; positivity))
  rw [group, members, labels] at network bound
  have log2 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have log3 : Real.logb 2 ((3 ^ k : ℕ) : ℝ) = k * Real.logb 2 3 := by
    push_cast
    rw [Real.logb_pow]
  rw [log2, log3] at bound
  refine ⟨free, network, bound, ?_, (six_labels_rate K).2⟩
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have log6 : Real.logb 2 6 = Real.logb 2 3 + 1 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  rw [log6, ← mul_div_mul_left (3 * Real.logb 2 3) (Real.logb 2 3 + 1) hk']
  congr 1 <;> ring

/-- **The rate has a limit.** Let `L` be the greatest lower bound of the rates. A block `p` with
rate below `L + ε`, repeated often enough, keeps every long message below `L + ε`. -/
theorem rate_limit :
    ∃ L : ℝ, IsGLB (rate K '' {p | 2 ≤ p}) L ∧ Tendsto (rate K) atTop (𝓝 L) := by
  have bounded : BddBelow (rate K '' {p | 2 ≤ p}) := by
    refine ⟨3 / 2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (rate_range K hp).1
  have glb := isGLB_csInf (s := rate K '' {p | 2 ≤ p}) ⟨_, 2, le_refl 2, rfl⟩ bounded
  refine ⟨_, glb, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = sInf (rate K '' {p | 2 ≤ p}) := ⟨_, rfl⟩
  rw [← hL] at glb ⊢
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨_, ⟨p, hp, rfl⟩, _, close⟩ := glb.exists_between (lt_add_of_pos_right L hε)
  have vanish : Tendsto (fun q : ℕ => rate K p * (1 + Real.logb 2 p / Real.logb 2 q)) atTop
      (𝓝 (rate K p * (1 + 0))) :=
    (((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
      |>.const_add 1).const_mul _
  rw [add_zero, mul_one] at vanish
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (vanish.eventually (gt_mem_nhds close))
  refine ⟨max Q 2, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := (le_max_right Q 2).trans hq.le
  have below : rate K q < L + ε :=
    (rate_le_of_block K hp hq2).trans_lt (hQ q ((le_max_left Q 2).trans hq.le))
  have above : L ≤ rate K q := glb.1 ⟨q, hq2, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ThirdCable

/-! ## Approaching three halves -/

section ThreeHalves

/-- **A sphere for `d = 3`, `M = 2`.** Its three vectors become `5`, `17` and `20`. Comparing the
sums with the doubles modulo `63` shows that there is no progression: the sums of different
members are `22`, `25` and `37`, and the doubles are `10`, `34` and `40`. -/
theorem second_sphere :
    Behrend.sphere 3 2 2 = {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} ∧
      (Behrend.sphere 3 2 2).image (Behrend.map (2 * 2)) = {5, 17, 20} ∧
      sphereSet 3 2 2 = ({5, 17, 20} : Finset (ZMod 63)) ∧ ProgressionFree (sphereSet 3 2 2) := by
  have numbers : sphereSet 3 2 2 = ({5, 17, 20} : Finset (ZMod 63)) := by decide
  refine ⟨by decide, by decide, numbers, ?_⟩
  rw [numbers]
  intro u hu v hv w hw h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd h (by decide)

/-- **All spheres for `d = 2`, `M = 3`.** No sphere has more than two vectors. The value `5`
gives the numbers `13` and `8` modulo `35`. -/
theorem all_spheres :
    (Behrend.sphere 2 3 0 = {![0, 0]} ∧ Behrend.sphere 2 3 1 = {![1, 0], ![0, 1]} ∧
      Behrend.sphere 2 3 2 = {![1, 1]} ∧ Behrend.sphere 2 3 4 = {![2, 0], ![0, 2]} ∧
      Behrend.sphere 2 3 5 = {![1, 2], ![2, 1]} ∧ Behrend.sphere 2 3 8 = {![2, 2]}) ∧
      (∀ k, (sphereSet 2 3 k).card ≤ 2) ∧ (sphereSet 2 3 5).card = 2 ∧
      sphereSet 2 3 5 = ({13, 8} : Finset (ZMod 35)) := by
  have table : ∀ v ∈ Behrend.box 2 3, (Behrend.sphere 2 3 (∑ t, v t ^ 2)).card ≤ 2 := by decide
  refine ⟨by decide, fun k => ?_, ?_, by decide⟩
  · rw [card_sphereSet (by norm_num) (by norm_num)]
    rcases (Behrend.sphere 2 3 k).eq_empty_or_nonempty with empty | ⟨v, hv⟩
    · simp [empty]
    · obtain ⟨inside, value⟩ := Finset.mem_filter.mp hv
      exact value ▸ table v inside
  · rw [card_sphereSet (by norm_num) (by norm_num)]
    decide

/-- **The block for `d = 10`.** Since `log₂ 10 < 3.33`, the bound is less than
`330 / 185.67 < 1.78`. -/
theorem block_ten :
    3 * (10 : ℝ) * (10 + 1) / (2 * (10 : ℝ) ^ 2 - 10 - 1 - Real.logb 2 10) < 1.78 := by
  have small := logb_lt_of_pow_lt (x := 10) (n := 133) (m := 40) (by norm_num) (by norm_num)
    (by norm_num)
  have log10 : Real.logb 2 10 < 3.33 := by norm_num at small ⊢; linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Carrying.** In base `2` the vectors on this sphere become `3, 5, 6, 9, 10, 12`, and
`3 + 9 = 2 · 6`. No addition of the vectors corresponds to this one. -/
theorem carrying :
    (Behrend.sphere 4 2 2).image (Behrend.map 2) = {3, 5, 6, 9, 10, 12} ∧ 3 + 9 = 2 * 6 ∧
      ∀ u ∈ Behrend.sphere 4 2 2, ∀ v ∈ Behrend.sphere 4 2 2, ∀ w ∈ Behrend.sphere 4 2 2,
        Behrend.map 2 u = 3 → Behrend.map 2 v = 9 → u + v ≠ 2 • w := by
  refine ⟨by decide, by norm_num, fun u hu v hv w hw three nine sum => ?_⟩
  obtain ⟨rfl, _⟩ := sphere_no_progression hu hv hw sum
  omega

/-- **Entries `0` and `1` need no sphere.** In each position `u_t + v_t = 2 w_t` is `0` or `2`. -/
theorem need_sphere_two {d : ℕ} (u v w : Fin d → ℕ) (hu : ∀ t, u t < 2) (hv : ∀ t, v t < 2)
    (hw : ∀ t, w t < 2) (h : u + v = 2 • w) : u = v ∧ v = w := by
  have position : ∀ t, u t = v t ∧ v t = w t := by
    intro t
    have sum := congrFun h t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at sum
    have := hu t
    have := hv t
    have := hw t
    omega
  exact ⟨funext fun t => (position t).1, funext fun t => (position t).2⟩

/-- **Larger entries need one.** The constant vectors `0`, `2` and `1` satisfy `u + v = 2w`. -/
theorem need_sphere_three {d M : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) :
    ∃ u v w : Fin d → ℕ, (∀ t, u t < M) ∧ (∀ t, v t < M) ∧ (∀ t, w t < M) ∧
      u + v = 2 • w ∧ u ≠ v := by
  refine ⟨fun _ => 0, fun _ => 2, fun _ => 1, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · funext t; simp
  · intro equal
    simpa using congrFun equal ⟨0, hd⟩

/-- A sphere becomes necessary as soon as an entry can lie strictly between two others. -/
theorem need_sphere {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) :
    (∀ u v w : Fin d → ℕ, (∀ t, u t < M) → (∀ t, v t < M) → (∀ t, w t < M) →
      u + v = 2 • w → u = v ∧ v = w) ↔ M = 2 := by
  constructor
  · intro free
    by_contra other
    obtain ⟨u, v, w, hu, hv, hw, sum, different⟩ := need_sphere_three hd (by omega : 3 ≤ M)
    exact different (free u v w hu hv hw sum).1
  · rintro rfl u v w hu hv hw sum
    exact need_sphere_two u v w hu hv hw sum

/-- **Not every length.** For `q = 2` every network costs at least `2 = 2 log₂ 2`. -/
theorem quantifiers_all :
    ¬ ∀ q : ℕ, 2 ≤ q → ∃ x y z, Realizes K q x y z ∧ cost x y z ≤ 1.6 * Real.logb 2 q := by
  intro all
  obtain ⟨x, y, z, ⟨a, b, c, network⟩, cheap⟩ := all 2 le_rfl
  have bound := ATG.Exercises.ExactNetwork.two_label_cost network
  simp only [Fintype.card_fin] at bound
  unfold cost at cheap
  norm_num at bound cheap
  linarith

/-- **No single `q` works for every `ε`.** Otherwise `ρ(q) ≤ 3/2`, which is never attained. -/
theorem quantifiers_one : ¬ ∃ q : ℕ, 2 ≤ q ∧ ∀ ε > 0, rate K q ≤ 3 / 2 + ε := by
  rintro ⟨q, hq, close⟩
  exact absurd (le_of_forall_pos_le_add close) (not_le.mpr (rate_gt K hq))

/-- **Long messages.** Take `ε = 0.01` and `q = 2 ^ N`, so that `log₂ q = N`. -/
theorem quantifiers_bits :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x y z, Realizes K (2 ^ N) x y z ∧ cost x y z ≤ 1.51 * N := by
  obtain ⟨Q, close⟩ := rate_within K (ε := 0.01) (by norm_num)
  refine ⟨max Q 1, fun N hN => ?_⟩
  have exceeds : Q ≤ 2 ^ N := ((le_max_left Q 1).trans hN).trans Nat.lt_two_pow_self.le
  have two_le : 2 ≤ 2 ^ N := Nat.le_self_pow (by have := (le_max_right Q 1).trans hN; omega) 2
  obtain ⟨x, y, z, network, value⟩ := exists_cheapest K (by omega : 1 ≤ 2 ^ N)
  have bits : Real.logb 2 ((2 ^ N : ℕ) : ℝ) = N := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  refine ⟨x, y, z, network, ?_⟩
  rw [← value, leastCost_eq_rate_mul K two_le, bits]
  exact mul_le_mul_of_nonneg_right ((close _ exceeds).2.trans_eq (by norm_num)) (Nat.cast_nonneg N)

/-- The first two statements are false and the third is true. -/
theorem quantifiers :
    (¬ ∀ q : ℕ, 2 ≤ q → ∃ x y z, Realizes K q x y z ∧ cost x y z ≤ 1.6 * Real.logb 2 q) ∧
      (¬ ∃ q : ℕ, 2 ≤ q ∧ ∀ ε > 0, rate K q ≤ 3 / 2 + ε) ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x y z, Realizes K (2 ^ N) x y z ∧ cost x y z ≤ 1.51 * N :=
  ⟨quantifiers_all K, quantifiers_one K, quantifiers_bits K⟩

/-- **A fixed digit size.** Let `M` stay fixed while `d` grows, and take spheres as large as
`behrend_sets` promises. There are only `M ^ d` vectors, so `log₂ |B| / d` tends to
`L = log₂ M`, and the bounds on the rate tend to `3(1 + L) / (1 + 2L)`. This is more than `3/2`
for every `M`, and it approaches `3/2` only as `M` grows. -/
theorem fixed_digit {M : ℕ} (hM : 2 ≤ M) (k : ℕ → ℕ)
    (large : ∀ d : ℕ, 1 ≤ d → (M : ℝ) ^ ((d : ℤ) - 2) / d ≤ (sphereSet d M (k d)).card) :
    Tendsto (fun d : ℕ => 3 * Real.logb 2 ((2 * M) ^ d - 1 : ℕ) /
        (Real.logb 2 ((2 * M) ^ d - 1 : ℕ) + Real.logb 2 (sphereSet d M (k d)).card)) atTop
        (𝓝 (3 * (1 + Real.logb 2 M) / (1 + 2 * Real.logb 2 M))) ∧
      3 / 2 < 3 * (1 + Real.logb 2 M) / (1 + 2 * Real.logb 2 M) ∧
      Tendsto (fun M : ℕ => 3 * (1 + Real.logb 2 M) / (1 + 2 * Real.logb 2 M)) atTop
        (𝓝 (3 / 2)) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have hL := logb_pos_of_two_le hM
  have gap : ∀ L : ℝ, 0 ≤ L → 3 * (1 + L) / (1 + 2 * L) = 3 / 2 + 3 / (2 * (1 + 2 * L)) := by
    intro L hL
    field_simp
    ring
  have inverse : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  -- One wire: `(2M)^d / 2 ≤ m ≤ (2M)^d`, so `log₂ m / d` tends to `log₂ (2M) = 1 + L`.
  have base : Real.logb 2 ((2 * M : ℕ) : ℝ) = 1 + Real.logb 2 M := by
    push_cast
    rw [Real.logb_mul (by norm_num) hM0.ne', Real.logb_self_eq_one (by norm_num)]
  have wire : Tendsto (fun d : ℕ => Real.logb 2 ((2 * M) ^ d - 1 : ℕ) / d) atTop
      (𝓝 (1 + Real.logb 2 M)) := by
    have lower : Tendsto (fun d : ℕ => 1 + Real.logb 2 M - 1 / (d : ℝ)) atTop
        (𝓝 (1 + Real.logb 2 M)) := by
      simpa using inverse.const_sub (1 + Real.logb 2 M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd' : (0 : ℝ) < d := by positivity
      have power : 2 ≤ (2 * M) ^ d :=
        (by omega : 2 ≤ 2 * M).trans (Nat.le_self_pow (by omega) _)
      have log_power : Real.logb 2 (((2 * M) ^ d : ℕ) : ℝ) = d * (1 + Real.logb 2 M) := by
        rw [Nat.cast_pow, Real.logb_pow, base]
    · rw [le_div_iff₀ hd', sub_mul, one_div, inv_mul_cancel₀ hd'.ne', mul_comm, ← log_power,
        sub_le_iff_le_add, ← Real.logb_self_eq_one (b := 2) (by norm_num),
        ← Real.logb_mul (by exact_mod_cast (by omega : (2 * M) ^ d - 1 ≠ 0)) (by norm_num)]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      exact_mod_cast (by omega : (2 * M) ^ d ≤ ((2 * M) ^ d - 1) * 2)
    · rw [div_le_iff₀ hd', mul_comm (1 + Real.logb 2 (M : ℝ)), ← log_power]
      refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
      · exact_mod_cast (by omega : 0 < (2 * M) ^ d - 1)
      · exact_mod_cast Nat.sub_le _ _
  -- The set: `M^(d-2) / d ≤ |B| ≤ M^d`, so `log₂ |B| / d` tends to `L`.
  have set : Tendsto (fun d : ℕ => Real.logb 2 (sphereSet d M (k d)).card / d) atTop
      (𝓝 (Real.logb 2 M)) := by
    have log_small : Tendsto (fun d : ℕ => Real.logb 2 d / (d : ℝ)) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).div_const (Real.log 2)
      rw [zero_div] at this
      refine this.congr fun d => ?_
      simp only [Function.comp_apply, id, Real.logb]
      ring
    have lower : Tendsto (fun d : ℕ => Real.logb 2 M - 2 * Real.logb 2 M * (1 / (d : ℝ)) -
        Real.logb 2 d / (d : ℝ)) atTop (𝓝 (Real.logb 2 M)) := by
      simpa using ((inverse.const_mul (2 * Real.logb 2 M)).const_sub (Real.logb 2 M)).sub log_small
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd' : (0 : ℝ) < d := by positivity
      have positive : (0 : ℝ) < (M : ℝ) ^ ((d : ℤ) - 2) / d := by positivity
      have members := positive.trans_le (large d hd)
    · have log_lower := Real.logb_le_logb_of_le (b := 2) (by norm_num) positive (large d hd)
      rw [Real.logb_div (by positivity) hd'.ne', ← Real.rpow_intCast,
        Real.logb_rpow_eq_mul_logb_of_pos hM0] at log_lower
      push_cast at log_lower
      rw [le_div_iff₀ hd']
      refine le_of_eq_of_le ?_ log_lower
      field_simp
    · have count : (sphereSet d M (k d)).card ≤ M ^ d := by
        rw [card_sphereSet hd (by omega)]
        exact (Finset.card_le_card Behrend.sphere_subset_box).trans_eq Behrend.card_box
      have log_upper := Real.logb_le_logb_of_le (b := 2) (by norm_num) members
        (show ((sphereSet d M (k d)).card : ℝ) ≤ (M : ℝ) ^ d by exact_mod_cast count)
      rw [Real.logb_pow] at log_upper
      rw [div_le_iff₀ hd']
      linarith
  refine ⟨?_, ?_, ?_⟩
  · have limit := (wire.const_mul 3).div (wire.add set) (by positivity)
    rw [show 1 + Real.logb 2 M + Real.logb 2 M = 1 + 2 * Real.logb 2 M by ring] at limit
    refine limit.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (d : ℝ) ≠ 0 := by positivity
    -- Divide numerator and denominator by `d`.
    simp only [Pi.div_apply]
    rw [← add_div, ← mul_div_assoc, div_div_div_cancel_right₀ hd']
  · rw [gap _ hL.le]
    have : 0 < 3 / (2 * (1 + 2 * Real.logb 2 M)) := by positivity
    linarith
  · have grows : Tendsto (fun M : ℕ => 2 * (1 + 2 * Real.logb 2 M)) atTop atTop :=
      ((tendsto_atTop_add_const_left _ 1 (((Real.tendsto_logb_atTop (by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))).const_mul_atTop
        (by norm_num)
    have limit := (grows.const_div_atTop 3).const_add (3 / 2)
    rw [add_zero] at limit
    refine limit.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with M hM
    exact (gap _ (logb_pos_of_two_le hM).le).symm

omit [Field K] in
/-- Let `s` be the smallest dimension. If `s = 1`, the others are at least `4`. If `s ≥ 3`, the
product is at least `27`. If `s = 2`, half the product is not the prime `5`. -/
theorem twelve_le_of_smallest {s u v : ℕ} (hsu : s ≤ u) (hsv : s ≤ v) (cut_u : 4 ≤ s * u)
    (cut_v : 4 ≤ s * v) (large : 9 ≤ s * u * v) : 12 ≤ s * u * v := by
  obtain h | h | h | h : s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  · subst h; omega
  · subst h
    have := Nat.mul_le_mul (by omega : 4 ≤ u) (by omega : 4 ≤ v)
    rw [one_mul]
    omega
  · subst h
    have not_five : u * v ≠ 5 := by
      intro five
      rcases (Nat.dvd_prime Nat.prime_five).mp ⟨v, five.symm⟩ with rfl | rfl <;> omega
    rw [mul_assoc] at large ⊢
    omega
  · have := Nat.mul_le_mul (Nat.mul_le_mul h (h.trans hsu)) (h.trans hsv)
    omega

/-- **Four labels.** The rate is more than `3/2`, so the product of the dimensions is at least
`9`. The cut bounds then make it at least `12`. -/
theorem four_labels {x y z : ℕ} (h : Realizes K 4 x y z) : Real.logb 2 12 ≤ cost x y z := by
  obtain ⟨hx, hy, hz⟩ := h.pos (by norm_num)
  obtain ⟨hA, hB, hC⟩ := h.cut_bounds
  have log4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have more : 3 < cost x y z := by
    refine lt_of_lt_of_le ?_ (leastCost_le h (by norm_num))
    rw [leastCost_eq_rate_mul K (by norm_num), log4]
    linarith [rate_gt K (q := 4) (by norm_num)]
  rw [cost_eq_logb hx hy hz] at more ⊢
  have large : 9 ≤ x * y * z := by
    by_contra small
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show ((x * y * z : ℕ) : ℝ) ≤ 2 ^ 3 by exact_mod_cast (by omega : x * y * z ≤ 2 ^ 3))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    norm_num at this more
    linarith
  refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
  have twelve : 12 ≤ x * y * z := by
    rcases le_total x y with xy | yx <;> rcases le_total y z with yz | zy <;>
      rcases le_total x z with xz | zx
    all_goals first
      | exact twelve_le_of_smallest ‹x ≤ y› ‹x ≤ z› hA hB large
      | (rw [show x * y * z = y * x * z by ring] at large ⊢
         exact twelve_le_of_smallest ‹y ≤ x› ‹y ≤ z› (by linarith [mul_comm x y]) hC large)
      | (rw [show x * y * z = z * x * y by ring] at large ⊢
         exact twelve_le_of_smallest ‹z ≤ x› ‹z ≤ y› (by linarith [mul_comm x z])
          (by linarith [mul_comm y z]) large)
      | exact twelve_le_of_smallest ‹x ≤ y› (‹x ≤ y›.trans ‹y ≤ z›) hA hB large
      | (rw [show x * y * z = y * x * z by ring] at large ⊢
         exact twelve_le_of_smallest ‹y ≤ x› (‹y ≤ x›.trans ‹x ≤ z›) (by linarith [mul_comm x y])
          hC large)
  exact_mod_cast twelve

/-! ### Triangles with other side lengths -/

/-- The cost when the sides `AB`, `AC` and `BC` have lengths `r`, `s` and `t`. -/
noncomputable def sideCost (r s t : ℝ) (x y z : ℕ) : ℝ :=
  r * Real.logb 2 x + s * Real.logb 2 y + t * Real.logb 2 z

/-- The least cost for `q` labels when the sides have lengths `r`, `s` and `t`. -/
noncomputable def leastSideCost (r s t : ℝ) (q : ℕ) : ℝ :=
  sInf {c | ∃ x y z, Realizes K q x y z ∧ c = sideCost r s t x y z}

/-- Repeating a network: `N ≥ 1` copies have wires `x ^ N`, `y ^ N`, `z ^ N`. -/
theorem realizes_pow {p x y z : ℕ} (h : Realizes K p x y z) {N : ℕ} (hN : 1 ≤ N) :
    Realizes K (p ^ N) (x ^ N) (y ^ N) (z ^ N) := by
  induction N, hN using Nat.le_induction with
  | base => simpa using h
  | succ N _ ih => simpa only [pow_succ] using ih.mul h

/-- **Any triangle.** The lower bound is `half_perimeter`. For the upper bound, the block from
spheres has three equal wires, so with the new lengths it costs `(r + s + t) / 3` times as much
as before. Combining networks does not use the lengths, so the block can be repeated. -/
theorem any_triangle {r s t : ℝ} (hr : r ≤ s + t) (hs : s ≤ r + t) (ht : t ≤ r + s) :
    Tendsto (fun q : ℕ => leastSideCost K r s t q / Real.logb 2 q) atTop
      (𝓝 ((r + s + t) / 2)) := by
  have perimeter : 0 ≤ r + s + t := by linarith
  have lower : ∀ q ≥ 1, ∀ x y z, Realizes K q x y z →
      (r + s + t) / 2 * Real.logb 2 q ≤ sideCost r s t x y z := by
    rintro q hq x y z ⟨a, b, c, h⟩
    simpa [sideCost] using ATG.Exercises.ExactNetwork.half_perimeter hq h r s t hr hs ht
  -- Repeat a block with equal wires, as in `rate_le_of_block`.
  have upper : ∀ p m q : ℕ, 2 ≤ p → 2 ≤ m → 2 ≤ q → Realizes K p m m m →
      leastSideCost K r s t q / Real.logb 2 q ≤
        (r + s + t) / 3 * (3 * Real.logb 2 m / Real.logb 2 p) *
          (1 + Real.logb 2 p / Real.logb 2 q) := by
    intro p m q hp hm hq block
    have logp := logb_pos_of_two_le hp
    have logq := logb_pos_of_two_le hq
    have logm := logb_pos_of_two_le hm
    obtain ⟨N, hN⟩ : ∃ N, N = Nat.clog p q := ⟨_, rfl⟩
    have enough : q ≤ p ^ N := hN ▸ Nat.le_pow_clog hp q
    have one_le : 1 ≤ N := hN ▸ Nat.clog_pos hp hq
    have fewer : p ^ (N - 1) < q := hN ▸ Nat.pow_pred_clog_lt_self hp hq
    have copies : (N : ℝ) * Real.logb 2 p < Real.logb 2 p + Real.logb 2 q := by
      have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
        (show (p : ℝ) ^ (N - 1) < q by exact_mod_cast fewer)
      rw [Real.logb_pow, Nat.cast_sub one_le, Nat.cast_one] at logs
      linarith
    have network := (realizes_pow K block one_le).mono enough
    have least : leastSideCost K r s t q ≤ (r + s + t) * (N * Real.logb 2 m) := by
      have bounded : BddBelow {c | ∃ x y z, Realizes K q x y z ∧ c = sideCost r s t x y z} := by
        refine ⟨(r + s + t) / 2 * Real.logb 2 q, ?_⟩
        rintro _ ⟨x, y, z, h, rfl⟩
        exact lower q (by omega) x y z h
      refine (csInf_le bounded ⟨_, _, _, network, rfl⟩).trans_eq ?_
      simp only [sideCost, Nat.cast_pow, Real.logb_pow]
      ring
    have count : (N : ℝ) ≤ (Real.logb 2 p + Real.logb 2 q) / Real.logb 2 p :=
      (le_div_iff₀ logp).mpr copies.le
    calc leastSideCost K r s t q / Real.logb 2 q
        ≤ (r + s + t) * ((Real.logb 2 p + Real.logb 2 q) / Real.logb 2 p * Real.logb 2 m) /
            Real.logb 2 q := by
          refine div_le_div_of_nonneg_right (least.trans ?_) logq.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right count logm.le) perimeter
      _ = _ := by
          field_simp
          ring
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- First choose the block, then let `q` grow.
  have bounds : Tendsto (fun d : ℕ => (r + s + t) / 3 *
      (3 * (d : ℝ) * (d + 1) / (2 * (d : ℝ) ^ 2 - d - 1 - Real.logb 2 d))) atTop
      (𝓝 ((r + s + t) / 2)) := by
    have := sphere_bound_tendsto.const_mul ((r + s + t) / 3)
    rwa [show (r + s + t) / 3 * (3 / 2) = (r + s + t) / 2 by ring] at this
  obtain ⟨d, close, hd⟩ := ((bounds.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))).and (eventually_ge_atTop 2)).exists
  obtain ⟨p, m, hp, hm, block, bound⟩ := sphere_network K hd
  have good := (mul_le_mul_of_nonneg_left bound
    (by positivity : 0 ≤ (r + s + t) / 3)).trans_lt close
  have vanish : Tendsto (fun q : ℕ => (r + s + t) / 3 * (3 * Real.logb 2 m / Real.logb 2 p) *
      (1 + Real.logb 2 p / Real.logb 2 q)) atTop
      (𝓝 ((r + s + t) / 3 * (3 * Real.logb 2 m / Real.logb 2 p) * (1 + 0))) :=
    (((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
      |>.const_add 1).const_mul _
  rw [add_zero, mul_one] at vanish
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (vanish.eventually (gt_mem_nhds good))
  refine ⟨max Q 2, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := (le_max_right Q 2).trans hq.le
  have below := (upper p m q hp hm hq2 block).trans_lt (hQ q ((le_max_left Q 2).trans hq.le))
  have above : (r + s + t) / 2 ≤ leastSideCost K r s t q / Real.logb 2 q := by
    rw [le_div_iff₀ (logb_pos_of_two_le hq2)]
    refine le_csInf ⟨_, _, _, _, path_realizes K q, rfl⟩ ?_
    rintro _ ⟨x, y, z, h, rfl⟩
    exact lower q (by omega) x y z h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Multiplying on the left by a matrix with independent columns keeps the rank. -/
theorem rank_mul_of_independent_columns {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] (b : Matrix l m K) (hb : b.rank = Fintype.card m)
    (Z : Matrix m n K) : (b * Z).rank = Z.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right b Z) ?_
  have injective : LinearMap.ker b.mulVecLin = ⊥ := by
    have nullity := LinearMap.finrank_range_add_finrank_ker b.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at nullity
    rw [Matrix.rank] at hb
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ injective
  have inverse : LinearMap.toMatrix' g * b = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at this
  calc Z.rank = (LinearMap.toMatrix' g * (b * Z)).rank := by
        rw [← Matrix.mul_assoc, inverse, Matrix.one_mul]
    _ ≤ (b * Z).rank := Matrix.rank_mul_le_right _ _

/-- **One slice again.** If `b` and `c` had independent columns, the slice `b Z cᵀ` would have
rank `n · rank X`. Its rank is `1`, which is not a multiple of `n ≥ 2`. -/
theorem slice_rank_one {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) {AB AC BC : Type} [Fintype AB]
    [Fintype AC] [Fintype BC] (hAB : Fintype.card AB = n) (hAC : Fintype.card AC = n)
    (hBC : Fintype.card BC = n) {a : Matrix (Fin q) (AB × AC) K} {b : Matrix (Fin q) (AB × BC) K}
    {c : Matrix (Fin q) (AC × BC) K} (h : contract a b c = sharedLabel q) :
    ¬ (b.rank = n ^ 2 ∧ c.rank = n ^ 2) := by
  classical
  rintro ⟨hb, hc⟩
  have columns_b : b.rank = Fintype.card (AB × BC) := by rw [hb, Fintype.card_prod, hAB, hBC, sq]
  have columns_c : c.rank = Fintype.card (AC × BC) := by rw [hc, Fintype.card_prod, hAC, hBC, sq]
  let i : Fin q := ⟨0, hq⟩
  let X : Matrix AB AC K := fun x y => a i (x, y)
  have ranks : 1 = n * X.rank := by
    calc 1 = (sliceA (contract a b c) i).rank := by rw [h, rank_sliceA_sharedLabel]
      _ = (b * (diagonalCopies BC X * c.transpose)).rank := by
          rw [sliceA_contract, Matrix.mul_assoc]
      _ = (diagonalCopies BC X * c.transpose).rank :=
          rank_mul_of_independent_columns K b columns_b _
      _ = (c * (diagonalCopies BC X).transpose).rank := by
          rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (diagonalCopies BC X).rank := by
          rw [rank_mul_of_independent_columns K c columns_c, Matrix.rank_transpose]
      _ = n * X.rank := by rw [rank_diagonalCopies, hBC]
  have : n = 1 := Nat.eq_one_of_mul_eq_one_right ranks.symm
  omega

end ThreeHalves

end ATG.Exercises.ManyCopies
