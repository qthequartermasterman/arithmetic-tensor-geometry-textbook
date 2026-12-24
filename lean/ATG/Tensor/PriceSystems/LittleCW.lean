import ATG.Tensor.PriceSystems

/-!
# Equal cut ranks, cheap summands

The worked example of the first section of chapter 5. The tensor `U_d` has coefficient `1`
exactly when one site holds the label `1` and the other two hold the same label `j ≥ 2`.

1. Every row of the flattening at `A` has an entry `1` in a column of its own, so the rank is
   `d`. The coefficients do not change when the sites are permuted, so the other flattenings
   have the same rank. The shared label with `d` values has these ranks too.
2. Collecting the terms by the site that holds the label `1` writes `U_d` as a sum of three
   networks, each with one cable of dimension `d - 1`.
3. At every cut the crossing products of the three networks add up to `2d - 1`. So the cut
   bounds allow a shared label with `2d - 1` values, at a cost of only about `1` per bit.

The labels `1, …, d` of the text are `0, …, d - 1` here. So the special label is `0`, and the
value `x` of a cable stands for the label `x + 1`.

## Sources

The arguments follow the manuscript. No upstream code is used here.
-/

open scoped BigOperators Topology

namespace ATG.Tensor.PriceSystems

open ATG.Tensor.ExactNetwork
open ATG.Tensor.ManyCopies (cost)

section Tensor

variable (K : Type) [Field K]

/-- The small Coppersmith–Winograd tensor `U_d`. -/
def littleCW (d : ℕ) : Fin d → Fin d → Fin d → K := fun i j k =>
  if (i.val = 0 ∧ j = k ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i = k ∧ i.val ≠ 0) ∨
    (k.val = 0 ∧ i = j ∧ i.val ≠ 0) then 1 else 0

variable {K}

/-- Exchanging the first two sites does not change the coefficients. -/
theorem littleCW_exchange {d : ℕ} (i j k : Fin d) : littleCW K d j i k = littleCW K d i j k := by
  unfold littleCW
  congr 1
  grind

/-- Moving the last site to the front does not change the coefficients. -/
theorem littleCW_rotate {d : ℕ} (i j k : Fin d) : littleCW K d k i j = littleCW K d i j k := by
  unfold littleCW
  congr 1
  grind

/-- Row `0` has an entry `1` in the column `(1, 1)`, and row `i ≥ 1` has one in the column
`(0, i)`. No column is used twice, so the rows are independent. -/
theorem rank_flattenA_littleCW {d : ℕ} (hd : 2 ≤ d) : (flattenA (littleCW K d)).rank = d := by
  let column : Fin d → Fin d × Fin d := fun i =>
    if i.val = 0 then (⟨1, by omega⟩, ⟨1, by omega⟩) else (⟨0, by omega⟩, i)
  have identity : (flattenA (littleCW K d)).submatrix id column = 1 := by
    ext i l
    by_cases hl : l.val = 0
    · simp only [Matrix.submatrix_apply, flattenA, column, hl, ite_true, littleCW,
        Matrix.one_apply, id]
      congr 1
      grind
    · simp only [Matrix.submatrix_apply, flattenA, column, hl, ite_false, littleCW,
        Matrix.one_apply, id]
      congr 1
      grind
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (flattenA (littleCW K d))
  · have bound := Matrix.rank_submatrix_le (flattenA (littleCW K d)) id column
    rwa [identity, Matrix.rank_one, Fintype.card_fin] at bound

/-- All three flattenings have rank `d`. -/
theorem rank_flattenings_littleCW {d : ℕ} (hd : 2 ≤ d) :
    (flattenA (littleCW K d)).rank = d ∧ (flattenB (littleCW K d)).rank = d ∧
      (flattenC (littleCW K d)).rank = d := by
  have atB : flattenB (littleCW K d) = flattenA (littleCW K d) := by
    ext j p
    exact (littleCW_exchange (K := K) p.1 j p.2).symm
  have atC : flattenC (littleCW K d) = flattenA (littleCW K d) := by
    ext k p
    exact (littleCW_rotate (K := K) p.1 p.2 k).symm
  rw [atB, atC]
  exact ⟨rank_flattenA_littleCW hd, rank_flattenA_littleCW hd, rank_flattenA_littleCW hd⟩

end Tensor

/-! ## Three networks with one cable each -/

section Networks

variable (K : Type) [Field K]

/-- A site that outputs the label `x + 1` when the cable carries `x`. -/
def readCable {n : ℕ} (i : Fin (n + 1)) (x : Fin n) : K := if i = x.succ then 1 else 0

/-- A site that outputs the special label whatever it sees. -/
def special {n : ℕ} (i : Fin (n + 1)) : K := if i = 0 then 1 else 0

/-- The networks `V_AB`, `V_AC` and `V_BC`, with their cables on the sides `AB`, `AC` and
`BC`. -/
def threeCables (n : ℕ) (hn : 1 ≤ n) :
    SumOfNetworks K (Fin (n + 1)) (Fin (n + 1)) (Fin (n + 1)) 3 where
  one_le := by norm_num
  dAB | 0 => n | 1 => 1 | 2 => 1
  dAC | 0 => 1 | 1 => n | 2 => 1
  dBC | 0 => 1 | 1 => 1 | 2 => n
  dAB_pos | 0 => hn | 1 => le_rfl | 2 => le_rfl
  dAC_pos | 0 => le_rfl | 1 => hn | 2 => le_rfl
  dBC_pos | 0 => le_rfl | 1 => le_rfl | 2 => hn
  a | 0 => fun i e => readCable K i e.1
    | 1 => fun i e => readCable K i e.2
    | 2 => fun i _ => special K i
  b | 0 => fun j e => readCable K j e.1
    | 1 => fun j _ => special K j
    | 2 => fun j e => readCable K j e.2
  c | 0 => fun k _ => special K k
    | 1 => fun k e => readCable K k e.1
    | 2 => fun k e => readCable K k e.2

variable {K}

/-- Two sites that read the same cable output the same label, which is not the special one. -/
theorem sum_readCable {n : ℕ} (i j : Fin (n + 1)) :
    ∑ x, readCable K i x * readCable K j x = if i = j ∧ i ≠ 0 then 1 else 0 := by
  induction i using Fin.cases with
  | zero => simp [readCable, (Fin.succ_ne_zero _).symm]
  | succ i =>
    simp only [readCable, Fin.succ_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ne_eq, Fin.succ_ne_zero, not_false_eq_true, and_true]
    exact if_congr eq_comm rfl rfl

/-- Collect the terms by the site that holds the special label. -/
theorem threeCables_tensor (n : ℕ) (hn : 1 ≤ n) :
    (threeCables K n hn).tensor = littleCW K (n + 1) := by
  funext i j k
  have atC : (threeCables K n hn).summand 0 i j k =
      (if i = j ∧ i ≠ 0 then 1 else 0) * special K k := by
    rw [← sum_readCable, Finset.sum_mul]
    change contract (AB := Fin n) (AC := Fin 1) (BC := Fin 1) (fun i e => readCable K i e.1)
      (fun j e => readCable K j e.1) (fun k _ => special K k) i j k = _
    simp [contract]
  have atB : (threeCables K n hn).summand 1 i j k =
      (if i = k ∧ i ≠ 0 then 1 else 0) * special K j := by
    rw [← sum_readCable, Finset.sum_mul]
    change contract (AB := Fin 1) (AC := Fin n) (BC := Fin 1) (fun i e => readCable K i e.2)
      (fun j _ => special K j) (fun k e => readCable K k e.1) i j k = _
    simp [contract, mul_right_comm]
  have atA : (threeCables K n hn).summand 2 i j k =
      (if j = k ∧ j ≠ 0 then 1 else 0) * special K i := by
    rw [← sum_readCable, Finset.sum_mul]
    change contract (AB := Fin 1) (AC := Fin 1) (BC := Fin n) (fun i _ => special K i)
      (fun j e => readCable K j e.2) (fun k e => readCable K k e.2) i j k = _
    simp only [contract, Fintype.sum_unique]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).trans (mul_comm _ _)
  simp only [SumOfNetworks.tensor, Finset.sum_apply, Fin.sum_univ_three, atA, atB, atC, special,
    littleCW, Fin.val_eq_zero_iff]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp_all

end Networks

/-! ## What the cuts see -/

section CannotSee

variable (K : Type) [Field K]

/-- **Cuts cannot see the whole triangle.** The flattenings of `U_d` have rank `d`. It is a sum
of three networks with one cable of dimension `d - 1` each, on different sides. Their crossing
products add up to `2d - 1` at every cut. -/
theorem cuts_cannot_see {d : ℕ} (hd : 2 ≤ d) :
    ((flattenA (littleCW K d)).rank = d ∧ (flattenB (littleCW K d)).rank = d ∧
      (flattenC (littleCW K d)).rank = d) ∧
    ∃ N : SumOfNetworks K (Fin d) (Fin d) (Fin d) 3,
      N.tensor = littleCW K d ∧
      (N.dAB = ![d - 1, 1, 1] ∧ N.dAC = ![1, d - 1, 1] ∧ N.dBC = ![1, 1, d - 1]) ∧
      (∀ r, N.summandCost r = Real.logb 2 (d - 1)) ∧
      N.largestCost = Real.logb 2 (d - 1) ∧
      ∑ r, N.dAB r * N.dAC r = 2 * d - 1 ∧ ∑ r, N.dAB r * N.dBC r = 2 * d - 1 ∧
        ∑ r, N.dAC r * N.dBC r = 2 * d - 1 := by
  refine ⟨rank_flattenings_littleCW hd, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have costs : ∀ r, (threeCables K n hn).summandCost r = Real.logb 2 ((n + 1 : ℕ) - 1) := by
    intro r
    fin_cases r <;> simp [SumOfNetworks.summandCost, threeCables, cost]
  refine ⟨threeCables K n hn, threeCables_tensor n hn, ⟨?_, ?_, ?_⟩, costs, ?_, ?_, ?_, ?_⟩
  · funext r; fin_cases r <;> rfl
  · funext r; fin_cases r <;> rfl
  · funext r; fin_cases r <;> rfl
  · obtain ⟨r, h⟩ := (threeCables K n hn).largestCost_isGreatest.1
    rw [← h, costs r]
  all_goals
    simp only [Fin.sum_univ_three, threeCables]
    omega

/-- **The worked example `U_3`**: its six terms, its flattening at `A`, the three ranks, and the
three networks of cost `1`. The columns of the matrix are ordered `11, 12, 13, 21, …, 33`. -/
theorem little_cw_three :
    (∀ i j k, littleCW K 3 i j k =
      let e (l i : Fin 3) : K := if i = l then 1 else 0
      e 0 i * e 1 j * e 1 k + e 0 i * e 2 j * e 2 k + e 1 i * e 0 j * e 1 k +
        e 2 i * e 0 j * e 2 k + e 1 i * e 1 j * e 0 k + e 2 i * e 2 j * e 0 k) ∧
    (flattenA (littleCW K 3)).submatrix id finProdFinEquiv.symm =
      (!![0, 0, 0, 0, 1, 0, 0, 0, 1;
          0, 1, 0, 1, 0, 0, 0, 0, 0;
          0, 0, 1, 0, 0, 0, 1, 0, 0] : Matrix (Fin 3) (Fin (3 * 3)) K) ∧
    ((flattenA (littleCW K 3)).rank = 3 ∧ (flattenB (littleCW K 3)).rank = 3 ∧
      (flattenC (littleCW K 3)).rank = 3) ∧
    ∃ N : SumOfNetworks K (Fin 3) (Fin 3) (Fin 3) 3,
      N.tensor = littleCW K 3 ∧
      (N.dAB = ![2, 1, 1] ∧ N.dAC = ![1, 2, 1] ∧ N.dBC = ![1, 1, 2]) ∧
      ∀ r, N.summandCost r = 1 := by
  refine ⟨?_, ?_, rank_flattenings_littleCW (by norm_num), ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [littleCW]
  · ext i p
    fin_cases i <;> fin_cases p <;>
      simp [flattenA, littleCW, finProdFinEquiv, Fin.divNat, Fin.modNat]
  · obtain ⟨N, h, dims, costs, -⟩ := (cuts_cannot_see K (d := 3) (by norm_num)).2
    refine ⟨N, h, dims, fun r => ?_⟩
    rw [costs r]
    norm_num

/-- `log₂(d - 1) / log₂(2d - 1)` tends to `1`: for `d ≥ 2` it lies between
`1 - log₂ 3 / log₂(2d - 1)` and `1`, because `2d - 1 ≤ 3 (d - 1)`. -/
theorem tendsto_cost_per_bit :
    Filter.Tendsto (fun d : ℕ => Real.logb 2 (d - 1) / Real.logb 2 (2 * d - 1))
      Filter.atTop (𝓝 1) := by
  have infinite : Filter.Tendsto (fun d : ℕ => Real.logb 2 (2 * (d : ℝ) - 1))
      Filter.atTop Filter.atTop := by
    refine (Real.tendsto_logb_atTop (by norm_num)).comp ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have lower : Filter.Tendsto (fun d : ℕ => 1 - Real.logb 2 3 / Real.logb 2 (2 * (d : ℝ) - 1))
      Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (infinite.const_div_atTop (Real.logb 2 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have positive : 0 < Real.logb 2 (2 * (d : ℝ) - 1) :=
      Real.logb_pos (by norm_num) (by linarith)
  · rw [sub_le_iff_le_add, ← add_div, one_le_div positive,
      ← Real.logb_mul (by linarith) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · rw [div_le_one positive]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- **Cuts give about one per bit.** Three networks of cost `log₂(d - 1)` satisfy all three cut
inequalities for `q = 2d - 1`, and the cost per bit tends to `1`. -/
theorem cut_data_one_per_bit :
    (∀ d : ℕ, 2 ≤ d → ∃ N : SumOfNetworks K (Fin d) (Fin d) (Fin d) 3,
      (∀ r, N.summandCost r = Real.logb 2 (d - 1)) ∧
      2 * d - 1 ≤ ∑ r, N.dAB r * N.dAC r ∧ 2 * d - 1 ≤ ∑ r, N.dAB r * N.dBC r ∧
        2 * d - 1 ≤ ∑ r, N.dAC r * N.dBC r) ∧
    Filter.Tendsto (fun d : ℕ => Real.logb 2 (d - 1) / Real.logb 2 (2 * d - 1))
      Filter.atTop (𝓝 1) := by
  refine ⟨fun d hd => ?_, tendsto_cost_per_bit⟩
  obtain ⟨N, -, -, costs, -, atA, atB, atC⟩ := (cuts_cannot_see K hd).2
  exact ⟨N, costs, atA.ge, atB.ge, atC.ge⟩

end CannotSee

end ATG.Tensor.PriceSystems
