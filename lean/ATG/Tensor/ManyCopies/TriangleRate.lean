import ATG.Tensor.ManyCopies.SphereSets
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The rate tends to three halves

The argument follows chapter 4:

1. For `d ≥ 2` take `M = 2^d`. The progression-free set from a sphere gives a block with
   rate at most `3d(d+1) / (2d² - d - 1 - log₂ d)`.
2. This bound tends to `3/2` as `d` grows.
3. Given `ε`, choose one block with rate at most `3/2 + ε/2` and keep it fixed. Repeating it
   costs another `ρ(p) log₂ p / log₂ q`, which is at most `ε/2` once `q` is large.

The lower bound `3/2` is the cost bound of chapter 1. By
`ATG.Tensor.ManyCopies.NeverAttained` it is never attained.

## Sources

No upstream code is copied. In openai/math (Apache-2.0, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`), the lemma `Triple.tri` in
`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Triangle.lean` proves the
corresponding bound for the prices of that library. It uses Mathlib's
`Behrend.roth_lower_bound`, whose choice of parameters is sharper than `M = 2^d`.
-/

open Filter Topology

namespace ATG.Tensor.ManyCopies

/-! ## Blocks from spheres -/

/-- The number of bits `2d² - d - 1 - log₂ d` that the block for `d` carries at least. -/
noncomputable def sphereBits (d : ℕ) : ℝ := 2 * (d : ℝ) ^ 2 - d - 1 - Real.logb 2 d

/-- The bound is `4` when `d = 2`, and it increases with `d`. -/
theorem four_le_sphereBits {d : ℕ} (hd : 2 ≤ d) : 4 ≤ sphereBits d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [sphereBits]
  | succ d hd ih =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    -- One more step adds `4d + 1` and takes away at most `log₂ (2d) - log₂ d = 1`.
    have log_step : Real.logb 2 ((d + 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 d := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num),
        ← Real.logb_mul (by norm_num) (by positivity)]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      push_cast
      linarith
    have increase : sphereBits d ≤ sphereBits (d + 1) := by
      unfold sphereBits
      push_cast at log_step ⊢
      nlinarith
    exact ih.trans increase

/-- **Blocks from spheres.** With `M = 2^d` the modulus is `m = 2^(d(d+1)) - 1`. The block has
`m |B|` labels and three wires of dimension `m`. This is its cost per bit. -/
theorem sphere_network (K : Type) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    ∃ p m : ℕ, 2 ≤ p ∧ 2 ≤ m ∧ Realizes K p m m m ∧
      3 * Real.logb 2 m / Real.logb 2 p ≤
        3 * d * (d + 1) / (2 * (d : ℝ) ^ 2 - d - 1 - Real.logb 2 d) := by
  -- The modulus is `m = 2^(d(d+1)) - 1`.
  have modulus : (2 * 2 ^ d) ^ d = 2 ^ (d * (d + 1)) := by
    rw [← pow_succ', ← pow_mul, mul_comm]
  have exponent : 6 ≤ d * (d + 1) := Nat.mul_le_mul hd (by omega : 3 ≤ d + 1)
  have halves : 2 ^ (d * (d + 1)) = 2 * 2 ^ (d * (d + 1) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have half_large : 2 ≤ 2 ^ (d * (d + 1) - 1) := Nat.le_self_pow (by omega) 2
  obtain ⟨B, free, large⟩ := behrend_sets (d := d) (M := 2 ^ d) (by omega)
    (Nat.le_self_pow (by omega) 2)
  generalize hm : (2 * 2 ^ d) ^ d - 1 = m at B free large
  rw [modulus] at hm
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  -- The set is large: `log₂ |B| ≥ d(d - 2) - log₂ d`.
  have hd' : (0 : ℝ) < d := by positivity
  have bound_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) ^ ((d : ℤ) - 2) / d := by positivity
  have nonempty : B.Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast bound_pos.trans_le large)
  have log_set : (d : ℝ) * (d - 2) - Real.logb 2 d ≤ Real.logb 2 B.card := by
    refine le_of_eq_of_le ?_ (Real.logb_le_logb_of_le (by norm_num) bound_pos large)
    rw [Real.logb_div (by positivity) hd'.ne', ← Real.rpow_intCast,
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Nat.cast_pow, Real.logb_pow,
      Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  -- One wire carries between `d(d + 1) - 1` and `d(d + 1)` bits.
  have wire_upper : Real.logb 2 m ≤ d * (d + 1) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show (m : ℝ) ≤ 2 ^ (d * (d + 1)) by exact_mod_cast (by omega : m ≤ 2 ^ (d * (d + 1))))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    exact_mod_cast this
  have wire_lower : (d : ℝ) * (d + 1) - 1 ≤ Real.logb 2 m := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show (2 : ℝ) ^ (d * (d + 1) - 1) ≤ m by
        exact_mod_cast (by omega : 2 ^ (d * (d + 1) - 1) ≤ m))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub (by omega)] at this
    exact_mod_cast this
  have bits : sphereBits d ≤ Real.logb 2 m + Real.logb 2 B.card := by
    unfold sphereBits
    linarith
  have network := progression_network K free
  rw [ZMod.card] at network
  have labels : Real.logb 2 ((m * B.card : ℕ) : ℝ) = Real.logb 2 m + Real.logb 2 B.card := by
    have members := nonempty.card_pos
    push_cast
    exact Real.logb_mul (by positivity) (by positivity)
  refine ⟨m * B.card, m, hm2.trans (Nat.le_mul_of_pos_right m nonempty.card_pos), hm2, network, ?_⟩
  rw [labels]
  exact div_le_div₀ (by positivity) (by linarith)
    (lt_of_lt_of_le (by norm_num) (four_le_sphereBits hd)) bits

/-- The least cost is at most the cost of the block, so its rate has the same bound. -/
theorem sphere_block (K : Type) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : ℕ, 2 ≤ p ∧ rate K p ≤ 3 * d * (d + 1) / (2 * (d : ℝ) ^ 2 - d - 1 - Real.logb 2 d) := by
  obtain ⟨p, m, hp, _, network, bound⟩ := sphere_network K hd
  refine ⟨p, hp, le_trans ?_ bound⟩
  refine div_le_div_of_nonneg_right ?_ (logb_pos_of_two_le hp).le
  refine (leastCost_le network (by omega)).trans_eq ?_
  unfold cost
  ring

/-- The leading terms are `3d²` and `2d²`, so the bound tends to `3/2`. -/
theorem sphere_bound_tendsto :
    Tendsto (fun d : ℕ => 3 * (d : ℝ) * (d + 1) / (2 * (d : ℝ) ^ 2 - d - 1 - Real.logb 2 d))
      atTop (𝓝 (3 / 2)) := by
  have inverse : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  -- `log₂ d ≤ d`, so the logarithm is small compared with `d²`.
  have log_small : Tendsto (fun d : ℕ => Real.logb 2 d / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ inverse
    · filter_upwards [eventually_ge_atTop 1] with d hd
      exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have log_le : Real.logb 2 d ≤ d := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hd'
          (show (d : ℝ) ≤ 2 ^ d by exact_mod_cast Nat.lt_two_pow_self.le)
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      rw [div_le_div_iff₀ (by positivity) hd']
      nlinarith
  have limit : Tendsto (fun d : ℕ => 3 * (1 + 1 / (d : ℝ)) /
      (2 - 1 / (d : ℝ) - 1 / (d : ℝ) * (1 / (d : ℝ)) - Real.logb 2 d / (d : ℝ) ^ 2))
      atTop (𝓝 (3 * (1 + 0) / (2 - 0 - 0 * 0 - 0))) :=
    ((inverse.const_add 1).const_mul 3).div
      (((inverse.const_sub 2).sub (inverse.mul inverse)).sub log_small) (by norm_num)
  rw [show (3 : ℝ) * (1 + 0) / (2 - 0 - 0 * 0 - 0) = 3 / 2 by norm_num] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd' : (d : ℝ) ≠ 0 := by positivity
  -- Divide numerator and denominator by `d²`.
  rw [← div_div_div_cancel_right₀ (pow_ne_zero 2 hd') (3 * (d : ℝ) * (d + 1))]
  congr 1 <;> field_simp

/-! ## The limit -/

/-- For every `δ > 0` some block has rate at most `3/2 + δ`. -/
theorem exists_good_block (K : Type) [Field K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, 2 ≤ p ∧ rate K p ≤ 3 / 2 + δ := by
  obtain ⟨d, close, hd⟩ := ((sphere_bound_tendsto.eventually
    (eventually_le_nhds (by linarith : (3 / 2 : ℝ) < 3 / 2 + δ))).and
      (eventually_ge_atTop 2)).exists
  obtain ⟨p, hp, block⟩ := sphere_block K hd
  exact ⟨p, hp, block.trans close⟩

/-- **Three halves per bit**, with the quantifiers of the text. First `ε` is given. Then a block
`p` with rate at most `3/2 + ε/2` is chosen, and only then `Q`, which depends on this block. -/
theorem rate_within (K : Type) [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, 3 / 2 ≤ rate K q ∧ rate K q ≤ 3 / 2 + ε := by
  obtain ⟨p, hp, block⟩ := exists_good_block K (half_pos hε)
  -- The cost of one block does not depend on `q`, so it is at most `(ε/2) log₂ q` for large `q`.
  obtain ⟨N, hN⟩ := exists_nat_ge (rate K p * Real.logb 2 p / (ε / 2))
  refine ⟨max 2 (2 ^ N), fun q hq => ?_⟩
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have logq := logb_pos_of_two_le hq2
  have long : (N : ℝ) ≤ Real.logb 2 q := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (show (2 : ℝ) ^ N ≤ q by exact_mod_cast (le_max_right _ _).trans hq)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  have last_block : rate K p * Real.logb 2 p / Real.logb 2 q ≤ ε / 2 := by
    rw [div_le_iff₀ logq, mul_comm (ε / 2)]
    exact (div_le_iff₀ (half_pos hε)).mp (hN.trans long)
  refine ⟨(rate_range K hq2).1, ?_⟩
  calc rate K q ≤ rate K p * (1 + Real.logb 2 p / Real.logb 2 q) := rate_le_of_block K hp hq2
    _ = rate K p + rate K p * Real.logb 2 p / Real.logb 2 q := by ring
    _ ≤ 3 / 2 + ε := by linarith

/-- **Three halves per bit.** For every `ε > 0` there is a `Q` with `3/2 ≤ ρ(q) ≤ 3/2 + ε` for
all `q ≥ Q`. In other words, `ρ(q)` tends to `3/2`. -/
theorem rate_tendsto (K : Type) [Field K] :
    (∀ ε > 0, ∃ Q : ℕ, ∀ q ≥ Q, 3 / 2 ≤ rate K q ∧ rate K q ≤ 3 / 2 + ε) ∧
      Tendsto (rate K) atTop (𝓝 (3 / 2)) := by
  refine ⟨fun ε hε => rate_within K hε, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨Q, close⟩ := rate_within K (half_pos hε)
  refine ⟨Q, fun q hq => ?_⟩
  obtain ⟨lower, upper⟩ := close q hq
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ATG.Tensor.ManyCopies
