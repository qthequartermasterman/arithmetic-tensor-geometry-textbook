import ATG.Exercises.ExactNetwork
import ATG.Tensor.ManyCopies

/-!
# Sums of networks

The first section of chapter 5. Several networks run side by side, and each site adds up
its own outputs:

1. A shared label with `q` values is a sum of `q` networks without cables.
2. Flattening is linear and the rank of a sum is at most the sum of the ranks. So the cut
   bound of chapter 1 holds for a sum of networks, with a sum of crossing products.
3. A crossing product is at most the product of all three dimensions. So if `m` networks add
   up to the shared label, the most expensive of them costs at least `log₂ q - log₂ m`.

Wires are listed in the order `AB`, `AC`, `BC`. A wire of dimension `d` has the values `Fin d`,
as in `ATG.Tensor.ManyCopies`.

`ATG.Tensor.PriceSystems.SpectralPoints` continues this module.

## Sources

The arguments follow the manuscript. No upstream code is used here.
-/

open scoped BigOperators

namespace ATG.Tensor.PriceSystems

open ATG.Tensor.ExactNetwork
open ATG.Tensor.ManyCopies (cost cost_eq_logb)

/-- A sum of `m ≥ 1` networks with the same output labels. The networks may have different
wires. Every wire has at least one value. -/
structure SumOfNetworks (K : Type) [Field K] (A B C : Type) (m : ℕ) where
  one_le : 1 ≤ m
  dAB : Fin m → ℕ
  dAC : Fin m → ℕ
  dBC : Fin m → ℕ
  dAB_pos : ∀ r, 1 ≤ dAB r
  dAC_pos : ∀ r, 1 ≤ dAC r
  dBC_pos : ∀ r, 1 ≤ dBC r
  a : ∀ r, Matrix A (Fin (dAB r) × Fin (dAC r)) K
  b : ∀ r, Matrix B (Fin (dAB r) × Fin (dBC r)) K
  c : ∀ r, Matrix C (Fin (dAC r) × Fin (dBC r)) K

namespace SumOfNetworks

variable {K : Type} [Field K] {A B C : Type} {m : ℕ} (N : SumOfNetworks K A B C m)

/-- The contraction `T⁽ʳ⁾` of network `r`. -/
def summand (r : Fin m) : A → B → C → K := contract (N.a r) (N.b r) (N.c r)

/-- The tensor `T⁽¹⁾ + ⋯ + T⁽ᵐ⁾`. -/
def tensor : A → B → C → K := ∑ r, N.summand r

/-- The cost of network `r`, when the sides have length one. -/
noncomputable def summandCost (r : Fin m) : ℝ := cost (N.dAB r) (N.dAC r) (N.dBC r)

/-- The largest cost of a summand. `largestCost_isGreatest` shows that it is attained. -/
noncomputable def largestCost : ℝ := ⨆ r, N.summandCost r

/-- The largest cost is the cost of some summand, and no summand costs more. -/
theorem largestCost_isGreatest : IsGreatest (Set.range N.summandCost) N.largestCost := by
  have : Nonempty (Fin m) := ⟨⟨0, N.one_le⟩⟩
  exact ⟨(Set.range_nonempty _).csSup_mem (Set.finite_range _),
    fun _ h => le_csSup (Set.finite_range _).bddAbove h⟩

theorem summandCost_le (r : Fin m) : N.summandCost r ≤ N.largestCost :=
  N.largestCost_isGreatest.2 ⟨r, rfl⟩

/-- No side of any summand carries a cable: every dimension is `1`. -/
def CableFree : Prop := ∀ r, N.dAB r = 1 ∧ N.dAC r = 1 ∧ N.dBC r = 1

end SumOfNetworks

/-! ## Enough summands need no cable -/

section CableFree

variable (K : Type) [Field K]

/-- Network `l` has sides of dimension one, and each site's matrix is the column `e_l`. -/
def cableFreeLabel {q : ℕ} (hq : 1 ≤ q) : SumOfNetworks K (Fin q) (Fin q) (Fin q) q where
  one_le := hq
  dAB _ := 1
  dAC _ := 1
  dBC _ := 1
  dAB_pos _ := le_rfl
  dAC_pos _ := le_rfl
  dBC_pos _ := le_rfl
  a l := fun i _ => Pi.single (M := fun _ => K) l 1 i
  b l := fun j _ => Pi.single (M := fun _ => K) l 1 j
  c l := fun k _ => Pi.single (M := fun _ => K) l 1 k

/-- **A label from cable-free networks.** The shared label is the sum of the `q` simple
tensors `e_l ⊗ e_l ⊗ e_l`, and each of them is a network without cables. -/
theorem sharedLabel_cable_free_sum {q : ℕ} (hq : 1 ≤ q) :
    ∃ N : SumOfNetworks K (Fin q) (Fin q) (Fin q) q,
      N.CableFree ∧ N.tensor = sharedLabel q ∧ N.largestCost = 0 := by
  refine ⟨cableFreeLabel K hq, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · funext i j k
    rw [sharedLabel_eq_sum]
    simp only [SumOfNetworks.tensor, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact ATG.Exercises.ExactNetwork.trivial_edges _ _ _ i j k
  · obtain ⟨r, h⟩ := (cableFreeLabel K hq).largestCost_isGreatest.1
    rw [← h]
    simp [SumOfNetworks.summandCost, cableFreeLabel, cost]

end CableFree

/-! ## Cuts for sums -/

section Cuts

variable {K : Type} [Field K]

/-- The rank of a sum of matrices is at most the sum of the ranks, by induction. -/
theorem rank_sum_le {ι R C : Type} [Finite R] [Fintype C] (s : Finset ι) (M : ι → Matrix R C K) :
    (∑ r ∈ s, M r).rank ≤ ∑ r ∈ s, (M r).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact (ATG.Exercises.ExactNetwork.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

variable {A B C : Type} {m : ℕ} (N : SumOfNetworks K A B C m)

/-- Flattening is linear. -/
theorem flattenA_tensor : flattenA N.tensor = ∑ r, flattenA (N.summand r) := by
  ext i jk
  simp [flattenA, SumOfNetworks.tensor, Finset.sum_apply, Matrix.sum_apply]

theorem flattenB_tensor : flattenB N.tensor = ∑ r, flattenB (N.summand r) := by
  ext i jk
  simp [flattenB, SumOfNetworks.tensor, Finset.sum_apply, Matrix.sum_apply]

theorem flattenC_tensor : flattenC N.tensor = ∑ r, flattenC (N.summand r) := by
  ext i jk
  simp [flattenC, SumOfNetworks.tensor, Finset.sum_apply, Matrix.sum_apply]

/-- **Cuts for sums.** The rank at a site is at most the sum of the crossing products of the
networks at that site. -/
theorem rank_flattenA_sum_le [Fintype A] [Fintype B] [Fintype C] :
    (flattenA N.tensor).rank ≤ ∑ r, N.dAB r * N.dAC r ∧
      (flattenB N.tensor).rank ≤ ∑ r, N.dAB r * N.dBC r ∧
      (flattenC N.tensor).rank ≤ ∑ r, N.dAC r * N.dBC r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [flattenA_tensor]
    refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    simpa [SumOfNetworks.summand] using rank_flattenA_contract_le (N.a r) (N.b r) (N.c r)
  · rw [flattenB_tensor]
    refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    simpa [SumOfNetworks.summand] using rank_flattenB_contract_le (N.a r) (N.b r) (N.c r)
  · rw [flattenC_tensor]
    refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    simpa [SumOfNetworks.summand] using rank_flattenC_contract_le (N.a r) (N.b r) (N.c r)

variable {q : ℕ} {N : SumOfNetworks K (Fin q) (Fin q) (Fin q) m}

/-- The cut at `A`, when the sum realizes the shared label. -/
theorem le_sum_crossing (h : N.tensor = sharedLabel q) : q ≤ ∑ r, N.dAB r * N.dAC r := by
  have bound := (rank_flattenA_sum_le N).1
  rwa [h, rank_flattenA_sharedLabel] at bound

/-- Without cables every crossing product is `1`, so at least `q` summands are needed. -/
theorem cable_free_sum_card (free : N.CableFree) (h : N.tensor = sharedLabel q) : q ≤ m := by
  simpa [(free _).1, (free _).2.1] using le_sum_crossing h

/-- **What cuts say about sums.** A crossing product is at most the product of all three
dimensions, which is at most `2 ^ c` for the largest cost `c`. So `q ≤ m · 2 ^ c`. -/
theorem cut_sum_cost_lower (hq : 1 ≤ q) (h : N.tensor = sharedLabel q) :
    Real.logb 2 q - Real.logb 2 m ≤ N.largestCost := by
  have crossing : ∀ r, ((N.dAB r * N.dAC r : ℕ) : ℝ) ≤ 2 ^ N.largestCost := by
    intro r
    have all : N.dAB r * N.dAC r ≤ N.dAB r * N.dAC r * N.dBC r :=
      Nat.le_mul_of_pos_right _ (N.dBC_pos r)
    have positive : 0 < N.dAB r * N.dAC r * N.dBC r :=
      Nat.mul_pos (Nat.mul_pos (N.dAB_pos r) (N.dAC_pos r)) (N.dBC_pos r)
    calc ((N.dAB r * N.dAC r : ℕ) : ℝ) ≤ (N.dAB r * N.dAC r * N.dBC r : ℕ) := by exact_mod_cast all
      _ = 2 ^ N.summandCost r := by
          rw [SumOfNetworks.summandCost, cost_eq_logb (N.dAB_pos r) (N.dAC_pos r) (N.dBC_pos r),
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast positive)]
      _ ≤ 2 ^ N.largestCost :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (N.summandCost_le r)
  have total : (q : ℝ) ≤ m * 2 ^ N.largestCost := by
    calc (q : ℝ) ≤ ((∑ r, N.dAB r * N.dAC r : ℕ) : ℝ) := by exact_mod_cast le_sum_crossing h
      _ = ∑ r, ((N.dAB r * N.dAC r : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _r : Fin m, (2 : ℝ) ^ N.largestCost := Finset.sum_le_sum fun r _ => crossing r
      _ = m * 2 ^ N.largestCost := by simp
  have hm : (0 : ℝ) < m := by exact_mod_cast N.one_le
  have logs := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hq) total
  rw [Real.logb_mul hm.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at logs
  linarith

end Cuts

end ATG.Tensor.PriceSystems
