import ATG.Tensor.PriceSystems

/-!
# Direct sums and spectral points

The start of the second section of chapter 5:

1. The direct sum of two tensors has a separate block of labels for each of them at every
   site.
2. Local maps that forget the block turn a direct sum into an ordinary sum. So a sum of
   tensors is a restriction of their direct sum.
3. A spectral point is a function on tensors that is `1` on `Δ₃(1)`, does not grow under
   restriction, adds over direct sums and multiplies over products grouped by site.
4. These rules give `Δ₃(q)` the value `q`, give every zero tensor the value `0`, and give
   every other tensor at least the value `1`.

Tensors are given by their coefficients, and local maps by matrices. The label sets are finite
types, which may be empty.

## Sources

Two parts are adapted from openai/math (Apache-2.0) at revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in `lean/OAI/LinearAlgebra/SpectralBooks/`. The
license text is in `lean/licenses/openai-math-LICENSE`.

* `PriceOrdinary.lean`: `sum_restricts_directSums` uses the local maps of
  `OAI.LinearAlgebra.SpectralBooks.SiteTensor.ordinary_add_restricts`. Upstream adds two
  tensors on any number of sites. Here there are three sites and any finite number of tensors,
  and the coefficients are computed directly.
* `Spectrum.lean`: `IsSpectralPoint` lists the same axioms as
  `OAI.LinearAlgebra.SpectralBooks.normalizedSpectrum`. Upstream states them for restriction
  classes and includes the value `0` at zero. Here they are stated for tensors, as in the text,
  and the value at zero is proved.
-/

open scoped BigOperators

namespace ATG.Tensor.PriceSystems

open ATG.Tensor.ExactNetwork
open ATG.Tensor.ManyCopies (siteProduct)

/-! ## Restriction in coordinates -/

section Restriction

variable {K : Type} [Field K]

/-- `S ≤ T`: matrices `P`, `Q`, `R` at the three sites turn `T` into `S`. -/
def Restricts {A B C A' B' C' : Type} [Fintype A'] [Fintype B'] [Fintype C']
    (S : A → B → C → K) (T : A' → B' → C' → K) : Prop :=
  ∃ (P : Matrix A A' K) (Q : Matrix B B' K) (R : Matrix C C' K),
    ∀ i j k, S i j k = ∑ i', ∑ j', ∑ k', P i i' * Q j j' * R k k' * T i' j' k'

variable {A B C A' B' C' : Type} [Fintype A'] [Fintype B'] [Fintype C']

/-- Selecting labels at each site gives a restriction. -/
theorem restricts_of_labels [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A → A') (g : B → B') (h : C → C') (T : A' → B' → C' → K) :
    Restricts (fun i j k => T (f i) (g j) (h k)) T := by
  refine ⟨fun i i' => if i' = f i then 1 else 0, fun j j' => if j' = g j then 1 else 0,
    fun k k' => if k' = h k then 1 else 0, fun i j k => ?_⟩
  simp [ite_mul, Finset.sum_ite_eq']

/-- Zero maps send every tensor to zero. -/
theorem zero_restricts (T : A' → B' → C' → K) : Restricts (0 : A → B → C → K) T :=
  ⟨0, 0, 0, fun i j k => by simp⟩

end Restriction

/-! ## Direct sums -/

section DirectSum

variable {K : Type} [Field K]

/-- The direct sum `S ⊕ T`. A coefficient with labels from both blocks is zero. -/
def directSum {A B C A' B' C' : Type} (S : A → B → C → K) (T : A' → B' → C' → K) :
    A ⊕ A' → B ⊕ B' → C ⊕ C' → K
  | .inl i, .inl j, .inl k => S i j k
  | .inr i, .inr j, .inr k => T i j k
  | _, _, _ => 0

/-- The direct sum `T⁽¹⁾ ⊕ ⋯ ⊕ T⁽ᵐ⁾` of tensors with the same labels. A label at a site is a
pair: the number of a tensor and one of its labels. -/
def directSums {ι A B C : Type} [DecidableEq ι] (T : ι → A → B → C → K) :
    ι × A → ι × B → ι × C → K :=
  fun i j k => if i.1 = j.1 ∧ j.1 = k.1 then T i.1 i.2 j.2 k.2 else 0

section

variable {ι A B C : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] [Fintype C]

/-- The local maps add the copies of each label: the entry at `(i, (r, i'))` is `1` if `i' = i`
and `0` otherwise. -/
theorem sum_restricts_directSums (T : ι → A → B → C → K) :
    Restricts (∑ r, T r) (directSums T) := by
  classical
  let fold (X : Type) [DecidableEq X] : Matrix X (ι × X) K := fun i p => if p.2 = i then 1 else 0
  refine ⟨fold A, fold B, fold C, fun i j k => ?_⟩
  -- Only the labels `i`, `j`, `k` contribute.
  have pick : ∑ p : ι × A, ∑ p' : ι × B, ∑ p'' : ι × C,
        fold A i p * fold B j p' * fold C k p'' * directSums T p p' p'' =
      ∑ r, ∑ r', ∑ r'', directSums T (r, i) (r', j) (r'', k) := by
    simp only [Fintype.sum_prod_type, fold]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    refine Finset.sum_congr rfl fun r'' _ => ?_
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
    simp
  -- Coefficients with labels from different copies are zero.
  rw [pick, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r (fun r' _ h => by simp [directSums, Ne.symm h]) (by simp),
    Finset.sum_eq_single r (fun r'' _ h => by simp [directSums, Ne.symm h]) (by simp)]
  simp [directSums]

end

/-- Put the local maps for the two blocks side by side, in a block diagonal matrix. -/
theorem directSum_mono {A B C A' B' C' D E F D' E' F' : Type}
    [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D'] [Fintype E'] [Fintype F']
    {S : A → B → C → K} {S' : A' → B' → C' → K} {T : D → E → F → K} {T' : D' → E' → F' → K}
    (hS : Restricts S S') (hT : Restricts T T') :
    Restricts (directSum S T) (directSum S' T') := by
  obtain ⟨P, Q, R, h⟩ := hS
  obtain ⟨P', Q', R', h'⟩ := hT
  refine ⟨Matrix.fromBlocks P 0 0 P', Matrix.fromBlocks Q 0 0 Q', Matrix.fromBlocks R 0 0 R', ?_⟩
  rintro (i | i) (j | j) (k | k) <;> simp [directSum, h, h']

variable (K) in
/-- **A sum is a restriction of a direct sum**, and direct sums respect restriction. -/
theorem add_restricts_directSum :
    (∀ {m : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : Fin m → A → B → C → K),
      Restricts (∑ r, T r) (directSums T)) ∧
    ∀ {A B C A' B' C' D E F D' E' F' : Type} [Fintype A'] [Fintype B'] [Fintype C']
      [Fintype D'] [Fintype E'] [Fintype F'] {S : A → B → C → K} {S' : A' → B' → C' → K}
      {T : D → E → F → K} {T' : D' → E' → F' → K},
      Restricts S S' → Restricts T T' → Restricts (directSum S T) (directSum S' T') :=
  ⟨sum_restricts_directSums, directSum_mono⟩

/-- Splitting off the last tensor writes a direct sum of `m + 1` tensors as a direct sum of
two, up to the names of the labels. -/
theorem directSums_succ {m : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (T : Fin (m + 1) → A → B → C → K) :
    Restricts (directSums T) (directSum (directSums fun r => T (Fin.castSucc r)) (T (Fin.last m))) ∧
      Restricts (directSum (directSums fun r => T (Fin.castSucc r)) (T (Fin.last m)))
        (directSums T) := by
  classical
  let split (X : Type) : Fin (m + 1) × X → (Fin m × X) ⊕ X :=
    fun p => Fin.lastCases (motive := fun _ => (Fin m × X) ⊕ X) (.inr p.2)
      (fun r => .inl (r, p.2)) p.1
  let join (X : Type) : (Fin m × X) ⊕ X → Fin (m + 1) × X :=
    Sum.elim (fun p => (Fin.castSucc p.1, p.2)) (fun x => (Fin.last m, x))
  have joined : ∀ i j k, directSums T (join A i) (join B j) (join C k) =
      directSum (directSums fun r => T (Fin.castSucc r)) (T (Fin.last m)) i j k := by
    rintro (i | i) (j | j) (k | k) <;>
      simp [join, directSums, directSum, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  have back : ∀ (X : Type) p, join X (split X p) = p := by
    rintro X ⟨r, x⟩
    induction r using Fin.lastCases <;> simp [split, join]
  constructor
  · have := restricts_of_labels (split A) (split B) (split C)
      (directSum (directSums fun r => T (Fin.castSucc r)) (T (Fin.last m)))
    simpa only [← joined, back] using this
  · have := restricts_of_labels (join A) (join B) (join C) (directSums T)
    simpa only [joined] using this

end DirectSum

/-! ## The axioms -/

section SpectralPoint

/-- A number for every three-site tensor over `K` with finite label sets. -/
abbrev TensorFunction (K : Type) : Type 1 :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C], (A → B → C → K) → ℝ

/-- **Spectral point.** These are Strassen's axioms. -/
structure IsSpectralPoint (K : Type) [Field K] (F : TensorFunction K) : Prop where
  nonneg : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : A → B → C → K), 0 ≤ F T
  normalized : F (sharedLabel (K := K) 1) = 1
  monotone : ∀ {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A']
    [Fintype B'] [Fintype C'] {S : A → B → C → K} {T : A' → B' → C' → K},
    Restricts S T → F S ≤ F T
  additive : ∀ {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A']
    [Fintype B'] [Fintype C'] (S : A → B → C → K) (T : A' → B' → C' → K),
    F (directSum S T) = F S + F T
  multiplicative : ∀ {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A']
    [Fintype B'] [Fintype C'] (S : A → B → C → K) (T : A' → B' → C' → K),
    F (siteProduct S T) = F S * F T

variable {K : Type} [Field K] {F : TensorFunction K}

namespace IsSpectralPoint

/-- Tensors that are restrictions of each other have the same value. -/
theorem eq_of_restricts (hF : IsSpectralPoint K F) {A B C A' B' C' : Type} [Fintype A]
    [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C'] {S : A → B → C → K}
    {T : A' → B' → C' → K} (h : Restricts S T) (h' : Restricts T S) : F S = F T :=
  le_antisymm (hF.monotone h) (hF.monotone h')

/-- The label sets of `Δ₃(p) ⊕ Δ₃(q)` can be renamed to those of `Δ₃(p + q)`. -/
theorem sharedLabel_add (hF : IsSpectralPoint K F) (p q : ℕ) :
    F (sharedLabel (K := K) (p + q)) =
      F (sharedLabel (K := K) p) + F (sharedLabel (K := K) q) := by
  rw [← hF.additive]
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  have renamed : ∀ i j k, sharedLabel (K := K) (p + q) (e i) (e j) (e k) =
      directSum (sharedLabel p) (sharedLabel q) i j k := by
    rintro (i | i) (j | j) (k | k) <;>
      simp only [sharedLabel, e.injective.eq_iff] <;> simp [directSum, sharedLabel]
  apply hF.eq_of_restricts
  · have := restricts_of_labels e.symm e.symm e.symm
      (directSum (sharedLabel (K := K) p) (sharedLabel q))
    simpa only [← renamed, Equiv.apply_symm_apply] using this
  · have := restricts_of_labels e e e (sharedLabel (K := K) (p + q))
    simpa only [renamed] using this

/-- `Z ⊕ Z` and `Z` are both zero, so `F(Z) = 2 F(Z)`. -/
theorem zero (hF : IsSpectralPoint K F) {A B C : Type} [Fintype A] [Fintype B] [Fintype C] :
    F (0 : A → B → C → K) = 0 := by
  let Z : Unit → Unit → Unit → K := 0
  have double : F (directSum Z Z) = F Z := by
    have : directSum Z Z = 0 := by
      funext i j k
      rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;> rfl
    rw [this]
    exact hF.eq_of_restricts (zero_restricts _) (zero_restricts _)
  rw [hF.additive] at double
  have : F (0 : A → B → C → K) = F Z :=
    hF.eq_of_restricts (zero_restricts _) (zero_restricts _)
  linarith

/-- Additivity and normalization give the shared label its number of values. -/
theorem sharedLabel_value (hF : IsSpectralPoint K F) (q : ℕ) :
    F (sharedLabel (K := K) q) = q := by
  induction q with
  | zero =>
    have : sharedLabel (K := K) 0 = 0 := by funext i; exact i.elim0
    rw [this, hF.zero, Nat.cast_zero]
  | succ q ih => rw [hF.sharedLabel_add, ih, hF.normalized, Nat.cast_succ]

/-- Keep one label at each site where the coefficient `c` is not zero, and divide by `c`. The
result is `Δ₃(1)`. -/
theorem one_le (hF : IsSpectralPoint K F) {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {T : A → B → C → K} (hT : T ≠ 0) : 1 ≤ F T := by
  classical
  obtain ⟨i, j, k, hc⟩ : ∃ i j k, T i j k ≠ 0 := by
    by_contra none
    push Not at none
    exact hT (funext fun i => funext fun j => funext fun k => none i j k)
  rw [← hF.normalized]
  refine hF.monotone ⟨fun _ i' => if i' = i then (T i j k)⁻¹ else 0,
    fun _ j' => if j' = j then 1 else 0, fun _ k' => if k' = k then 1 else 0, fun x y z => ?_⟩
  have equal : sharedLabel (K := K) 1 x y z = 1 := by
    simp [sharedLabel, Subsingleton.elim x y, Subsingleton.elim y z]
  simp [equal, ite_mul, hc]

/-- Additivity for a direct sum of `m` tensors, by induction on `m`. -/
theorem directSums_value (hF : IsSpectralPoint K F) {A B C : Type} [Fintype A] [Fintype B]
    [Fintype C] {m : ℕ} (T : Fin m → A → B → C → K) : F (directSums T) = ∑ r, F (T r) := by
  induction m with
  | zero =>
    have : directSums T = 0 := by funext i; exact i.1.elim0
    rw [this, hF.zero, Fin.sum_univ_zero]
  | succ m ih =>
    rw [hF.eq_of_restricts (directSums_succ T).1 (directSums_succ T).2, hF.additive, ih,
      Fin.sum_univ_castSucc]

end IsSpectralPoint

/-- **First consequences** of the axioms. -/
theorem spectral_basics (hF : IsSpectralPoint K F) :
    (∀ q : ℕ, 1 ≤ q → F (sharedLabel (K := K) q) = q) ∧
      (∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C], F (0 : A → B → C → K) = 0) ∧
      ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {T : A → B → C → K},
        T ≠ 0 → 1 ≤ F T :=
  ⟨fun q _ => hF.sharedLabel_value q, hF.zero, hF.one_le⟩

end SpectralPoint

end ATG.Tensor.PriceSystems
