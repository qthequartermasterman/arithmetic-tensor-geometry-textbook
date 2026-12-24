import ATG.Exercises.ExactNetwork
import ATG.Tensor.SeveralWires
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Exercise solutions for chapter 2

These are the exercises on local maps and contraction, in the order of the book. Each proof
follows the written solution. No exercise requires a reader to use Lean.

Labels start at `0` in Lean, so the book's `e₁`, `e₂` are `e 0`, `e 1`. The proofs are written
for this book. No code is copied from openai/math.
-/

open scoped BigOperators TensorProduct

namespace ATG.Exercises.ChapterTwo

open ATG.Tensor.LocalMaps

section LocalMaps

variable {K : Type*} [Field K]

/-! ## Restriction -/

/-- **One summand survives.** The image is `e₁ ⊗ e₂ ⊗ e₂`. -/
theorem exercise1 (A : Fin 3 → (Fin 2 → K) →ₗ[K] (Fin 2 → K))
    (first : A 0 (Pi.single 0 1) = 0) (second : A 0 (Pi.single 1 1) = Pi.single 0 1)
    (identity₁ : A 1 = LinearMap.id) (identity₂ : A 2 = LinearMap.id) :
    PiTensorProduct.map A (sharedLabelTensor K 2) =
      PiTensorProduct.tprod K ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1] := by
  rw [shared_label_image_sum, Fin.sum_univ_two]
  -- The first summand has the factor `0` at the first site.
  have gone : PiTensorProduct.tprod K (fun s => A s (Pi.single 0 1)) = 0 :=
    MultilinearMap.map_coord_zero _ 0 first
  rw [gone, zero_add]
  congr 1
  funext s
  fin_cases s
  · exact second
  · simp [identity₁]
  · simp [identity₂]

section Restriction

variable {d : ℕ} {U V W : Fin d → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- **Every tensor is a restriction of itself.** Use the identity at each site. -/
theorem exercise2 (t : ⨂[K] i, V i) : restriction t t :=
  ⟨fun _ => LinearMap.id, by rw [PiTensorProduct.map_id, LinearMap.id_apply]⟩

/-- **The zero tensor.** Replace the local map at one site by zero. There is a site because the
book assumes `d ≥ 1`. -/
theorem exercise3 (hd : 1 ≤ d) {t : ⨂[K] i, V i} {s : ⨂[K] i, U i} (h : restriction t s) :
    restriction (0 : ⨂[K] i, V i) s := by
  obtain ⟨A, -⟩ := h
  let site : Fin d := ⟨0, hd⟩
  refine ⟨Function.update A site 0, ?_⟩
  have zero : PiTensorProduct.map (Function.update A site 0) = 0 := by
    apply PiTensorProduct.ext
    ext u
    change PiTensorProduct.map (Function.update A site 0) (PiTensorProduct.tprod K u) = 0
    rw [product_map_simple]
    exact MultilinearMap.map_coord_zero _ site (by simp)
  rw [zero, LinearMap.zero_apply]

/-- **The direction of the composites.** `A i` goes from `U i` to `V i` and `B i` from `V i` to
`W i`. So `B i ∘ A i` goes from the source `U i` to the target `W i`, and it applies `A i` first.
These composites send `s` to `r`. -/
theorem exercise7 (A : ∀ i, U i →ₗ[K] V i) (B : ∀ i, V i →ₗ[K] W i)
    {s : ⨂[K] i, U i} {t : ⨂[K] i, V i} {r : ⨂[K] i, W i}
    (ht : t = PiTensorProduct.map A s) (hr : r = PiTensorProduct.map B t) :
    (∀ i u, (B i ∘ₗ A i) u = B i (A i u)) ∧
      r = PiTensorProduct.map (fun i => B i ∘ₗ A i) s :=
  ⟨fun _ _ => rfl, by rw [hr, ht, product_map_comp]⟩

end Restriction

/-! ### A local map that is not injective -/

/-- The output spaces `K`, `K²` and `K²`. -/
def Outputs (K : Type*) : Fin 3 → Type _
  | 0 => K
  | 1 => Fin 2 → K
  | 2 => Fin 2 → K

instance : ∀ s, AddCommGroup (Outputs K s)
  | 0 => inferInstanceAs (AddCommGroup K)
  | 1 => inferInstanceAs (AddCommGroup (Fin 2 → K))
  | 2 => inferInstanceAs (AddCommGroup (Fin 2 → K))

instance : ∀ s, Module K (Outputs K s)
  | 0 => inferInstanceAs (Module K K)
  | 1 => inferInstanceAs (Module K (Fin 2 → K))
  | 2 => inferInstanceAs (Module K (Fin 2 → K))

/-- The projection `e₁ ↦ 1`, `e₂ ↦ 0` at the first site, and identities at the others. -/
def projectFirst : ∀ s, (Fin 2 → K) →ₗ[K] Outputs K s
  | 0 => LinearMap.proj 0
  | 1 => LinearMap.id
  | 2 => LinearMap.id

/-- The first coordinate at each site. -/
def firstCoordinate : ∀ s, Outputs K s →ₗ[K] K
  | 0 => LinearMap.id
  | 1 => LinearMap.proj 0
  | 2 => LinearMap.proj 0

/-- **A projection with a nonzero image.** The projection sends `e₂` to `0`, so it is not
injective. The image of the shared label is `1 ⊗ e₁ ⊗ e₁`. It is not zero, because the product of
the first coordinates is `1`. -/
theorem exercise8 :
    ¬ Function.Injective (projectFirst (K := K) 0) ∧
      PiTensorProduct.map (projectFirst (K := K)) (sharedLabelTensor K 2) =
        PiTensorProduct.tprod K (fun s => projectFirst (K := K) s (Pi.single 0 1)) ∧
      PiTensorProduct.map (projectFirst (K := K)) (sharedLabelTensor K 2) ≠ 0 := by
  have kills : projectFirst (K := K) 0 (Pi.single 1 1) = 0 := by
    change (Pi.single 1 1 : Fin 2 → K) 0 = 0
    simp
  have image : PiTensorProduct.map (projectFirst (K := K)) (sharedLabelTensor K 2) =
      PiTensorProduct.tprod K (fun s => projectFirst (K := K) s (Pi.single 0 1)) := by
    rw [shared_label_image_sum, Fin.sum_univ_two]
    have gone : PiTensorProduct.tprod K (fun s => projectFirst (K := K) s (Pi.single 1 1)) = 0 :=
      MultilinearMap.map_coord_zero _ 0 kills
    rw [gone, add_zero]
  refine ⟨fun injective => ?_, image, fun zero => ?_⟩
  · have := injective (kills.trans (map_zero _).symm)
    simpa using congrFun this 1
  · have value := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra K (Fin 3) K).compLinearMap firstCoordinate))
      (image.symm.trans zero)
    rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_three] at value
    change (Pi.single 0 1 : Fin 2 → K) 0 * (Pi.single 0 1 : Fin 2 → K) 0 *
      (Pi.single 0 1 : Fin 2 → K) 0 = 0 at value
    simp at value

/-! ## Dual bases -/

section DualBases

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem dualBasis_basis (e : Module.Basis (Fin 2) K V) (i j : Fin 2) :
    e.dualBasis i (e j) = if i = j then 1 else 0 := by
  simp [Finsupp.single_apply, eq_comm]

/-- **Evaluation.** A network without outputs has `W = K`. The contraction of `v ⊗ φ` is
`φ(v) = 1 · 2 + (-4) · 3 = -10`. -/
theorem exercise4 (e : Module.Basis (Fin 2) K V) :
    contraction ((1 : K) ⊗ₜ[K] ((e 0 - (4 : K) • e 1) ⊗ₜ[K]
      ((2 : K) • e.dualBasis 0 + (3 : K) • e.dualBasis 1))) = -10 := by
  rw [contraction_simple]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_smul, dualBasis_basis,
    smul_eq_mul]
  norm_num

/-- The basis `f₁ = e₁ + e₂`, `f₂ = e₂`: apply `v ↦ v + e¹(v) e₂` to the old basis. The inverse
map subtracts `e¹(v) e₂`. -/
noncomputable def newBasis (e : Module.Basis (Fin 2) K V) : Module.Basis (Fin 2) K V :=
  e.map (LinearEquiv.ofLinearMap
    (LinearMap.id + (e.dualBasis 0).smulRight (e 1))
    (LinearMap.id - (e.dualBasis 0).smulRight (e 1))
    (by ext v; simp) (by ext v; simp))

theorem newBasis_zero (e : Module.Basis (Fin 2) K V) : newBasis e 0 = e 0 + e 1 := by
  simp [newBasis]

theorem newBasis_one (e : Module.Basis (Fin 2) K V) : newBasis e 1 = e 1 := by
  simp [newBasis]

/-- **The dual basis.** `f¹ = e¹` and `f² = e² - e¹`. -/
theorem exercise5 (e : Module.Basis (Fin 2) K V) :
    (newBasis e 0 = e 0 + e 1 ∧ newBasis e 1 = e 1) ∧
      (newBasis e).dualBasis 0 = e.dualBasis 0 ∧
      (newBasis e).dualBasis 1 = e.dualBasis 1 - e.dualBasis 0 := by
  -- Compare the values on `f₁` and `f₂`.
  refine ⟨⟨newBasis_zero e, newBasis_one e⟩, ?_, ?_⟩
  · refine (newBasis e).ext fun j => ?_
    rw [dualBasis_basis]
    fin_cases j
    · simp [newBasis_zero, dualBasis_basis, -Module.Basis.coe_dualBasis]
    · simp [newBasis_one, dualBasis_basis, -Module.Basis.coe_dualBasis]
  · refine (newBasis e).ext fun j => ?_
    rw [dualBasis_basis]
    fin_cases j
    · simp [newBasis_zero, dualBasis_basis, -Module.Basis.coe_dualBasis]
    · simp [newBasis_one, dualBasis_basis, -Module.Basis.coe_dualBasis]

/-- **Expanding a vector.** `f¹(e₁) f₁ + f²(e₁) f₂ = f₁ - f₂ = e₁`. -/
theorem exercise6 (e : Module.Basis (Fin 2) K V) :
    ∑ i, (newBasis e).dualBasis i (e 0) • newBasis e i = newBasis e 0 - newBasis e 1 ∧
      newBasis e 0 - newBasis e 1 = e 0 := by
  obtain ⟨-, one, two⟩ := exercise5 e
  constructor
  · rw [Fin.sum_univ_two, one, two, LinearMap.sub_apply, dualBasis_basis, dualBasis_basis]
    simp [sub_eq_add_neg]
  · rw [newBasis_zero, newBasis_one, add_sub_cancel_right]

/-- **Why the covectors must change.** The contraction is evaluation. With the dual basis of `f`,
the vector `v` is still `Σ fⁱ(v) fᵢ`, so the sum over the wire is `φ(v)`. With the old covectors
`eⁱ` and the new vectors `fᵢ`, the sum is right for all `v` and `φ` only if the basis has not
changed. -/
theorem exercise9 {ι : Type*} [Fintype ι] [DecidableEq ι] (e f : Module.Basis ι K V) :
    (∀ v, ∑ i, f.dualBasis i v • f i = v) ∧
      (∀ v (φ : Module.Dual K V), ∑ i, f.dualBasis i v * φ (f i) = φ v) ∧
      ((∀ v (φ : Module.Dual K V), ∑ i, e.dualBasis i v * φ (f i) = φ v) ↔ f = e) := by
  refine ⟨fun v => by simp, dual_basis_sum f, fun right => ?_, ?_⟩
  · -- For `v = eⱼ` the sum is `φ(fⱼ)`. It equals `φ(eⱼ)` for every `φ`.
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    refine (Module.forall_dual_apply_eq_zero_iff K (f j - e j)).mp ?_ |> sub_eq_zero.mp
    intro φ
    have := right (e j) φ
    rw [Finset.sum_eq_single j (fun i _ ne => by simp [ne.symm])
      (by simp)] at this
    rw [map_sub, sub_eq_zero, ← this]
    simp
  · rintro rfl
    exact dual_basis_sum f

end DualBases

/-! ## Two wires -/

section TwoWires

variable {V : Fin 2 → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]

/-- One element for each of the two wires. -/
def both {P : Fin 2 → Type*} (x : P 0) (y : P 1) : ∀ r, P r
  | 0 => x
  | 1 => y

/-- The first factor `(e₁ + 2e₂) ⊗ (3e¹ + e²)` of the first summand. -/
noncomputable def pairE (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    V 0 ⊗[K] Module.Dual K (V 0) :=
  (e 0 0 + (2 : K) • e 0 1) ⊗ₜ[K] ((3 : K) • (e 0).dualBasis 0 + (e 0).dualBasis 1)

/-- The second factor `(f₁ - f₂) ⊗ (2f¹ + f²)` of the first summand. -/
noncomputable def pairF (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    V 1 ⊗[K] Module.Dual K (V 1) :=
  (e 1 0 - e 1 1) ⊗ₜ[K] ((2 : K) • (e 1).dualBasis 0 + (e 1).dualBasis 1)

/-- The tensor `X` of the exercise. Wire `0` is `E` with basis `e 0`, and wire `1` is `F` with
basis `e 1`. There are no outputs, so `W = K`. -/
noncomputable def twoWires (e : ∀ r, Module.Basis (Fin 2) K (V r)) : K ⊗[K] DualPairs K V :=
  (1 : K) ⊗ₜ[K] PiTensorProduct.tprod K
      (both (P := fun r => V r ⊗[K] Module.Dual K (V r)) (pairE e) (pairF e)) +
    (1 : K) ⊗ₜ[K] PiTensorProduct.tprod K
      (both (P := fun r => V r ⊗[K] Module.Dual K (V r))
        (e 0 1 ⊗ₜ[K] (e 0).dualBasis 1) (e 1 0 ⊗ₜ[K] (e 1).dualBasis 0))

theorem contract_pairE (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    contractRight K (V 0) (pairE e) = 5 := by
  rw [pairE, contractRight_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, dualBasis_basis,
    smul_eq_mul]
  norm_num

theorem contract_pairF (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    contractRight K (V 1) (pairF e) = 1 := by
  rw [pairF, contractRight_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_sub, dualBasis_basis, smul_eq_mul]
  norm_num

theorem contract_matching (e : ∀ r, Module.Basis (Fin 2) K (V r)) (r i : Fin 2) :
    contractRight K (V r) (e r i ⊗ₜ[K] (e r).dualBasis i) = 1 := by
  rw [contractRight_apply, dualBasis_basis, ite_eq_left rfl]

/-- One element for the only wire that is left. -/
def alone {P : Fin 1 → Type*} (x : P 0) : ∀ r, P r
  | 0 => x

/-- The pair `x` on the wire `F`, after `E` has been contracted. -/
noncomputable def onF (x : V 1 ⊗[K] Module.Dual K (V 1)) :
    DualPairs K (fun r : Fin 1 => V (Fin.succAbove 0 r)) :=
  PiTensorProduct.tprod K (alone (P := fun r : Fin 1 =>
    V (Fin.succAbove 0 r) ⊗[K] Module.Dual K (V (Fin.succAbove 0 r))) x)

/-- The pair `x` on the wire `E`, after `F` has been contracted. -/
noncomputable def onE (x : V 0 ⊗[K] Module.Dual K (V 0)) :
    DualPairs K (fun r : Fin 1 => V (Fin.succAbove 1 r)) :=
  PiTensorProduct.tprod K (alone (P := fun r : Fin 1 =>
    V (Fin.succAbove 1 r) ⊗[K] Module.Dual K (V (Fin.succAbove 1 r))) x)

/-- Contracting `E` in a simple tensor leaves the wire `F` and a scalar. -/
theorem contract_E (x : V 0 ⊗[K] Module.Dual K (V 0)) (y : V 1 ⊗[K] Module.Dual K (V 1)) :
    contractPair 0 ((1 : K) ⊗ₜ[K] PiTensorProduct.tprod K
      (both (P := fun r => V r ⊗[K] Module.Dual K (V r)) x y)) =
        contractRight K (V 0) x ⊗ₜ[K] onF y := by
  rw [contractPair_simple, smul_eq_mul, mul_one, onF]
  congr 2
  funext r
  fin_cases r
  rfl

/-- Contracting `F` in a simple tensor leaves the wire `E` and a scalar. -/
theorem contract_F (x : V 0 ⊗[K] Module.Dual K (V 0)) (y : V 1 ⊗[K] Module.Dual K (V 1)) :
    contractPair 1 ((1 : K) ⊗ₜ[K] PiTensorProduct.tprod K
      (both (P := fun r => V r ⊗[K] Module.Dual K (V r)) x y)) =
        contractRight K (V 1) y ⊗ₜ[K] onE x := by
  rw [contractPair_simple, smul_eq_mul, mul_one, onE]
  congr 2
  funext r
  fin_cases r
  rfl

/-- Contracting the last wire evaluates it. -/
theorem contract_last_F (c : K) (y : V 1 ⊗[K] Module.Dual K (V 1)) :
    contractInOrder (.next 0 .done) (fun r : Fin 1 => V (Fin.succAbove 0 r)) (c ⊗ₜ[K] onF y) =
      contractRight K (V 1) y * c := by
  rw [onF, contractInOrder_simple, Fin.prod_univ_one, smul_eq_mul]
  rfl

@[inherit_doc contract_last_F]
theorem contract_last_E (c : K) (x : V 0 ⊗[K] Module.Dual K (V 0)) :
    contractInOrder (.next 0 .done) (fun r : Fin 1 => V (Fin.succAbove 1 r)) (c ⊗ₜ[K] onE x) =
      contractRight K (V 0) x * c := by
  rw [onE, contractInOrder_simple, Fin.prod_univ_one, smul_eq_mul]
  rfl

/-- **`E` first.** The first pair contributes `5` and `1`. This leaves
`5 (f₁ - f₂) ⊗ (2f¹ + f²) + f₁ ⊗ f¹`, whose contraction is `5 (2 - 1) + 1 = 6`. -/
theorem two_wires_first (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    contractPair 0 (twoWires e) =
        (5 : K) ⊗ₜ[K] onF (pairF e) + (1 : K) ⊗ₜ[K] onF (e 1 0 ⊗ₜ[K] (e 1).dualBasis 0) ∧
      contractInOrder (.next 0 (.next 0 .done)) V (twoWires e) = 6 := by
  have first : contractPair 0 (twoWires e) =
      (5 : K) ⊗ₜ[K] onF (pairF e) + (1 : K) ⊗ₜ[K] onF (e 1 0 ⊗ₜ[K] (e 1).dualBasis 0) := by
    rw [twoWires, map_add, contract_E, contract_E, contract_pairE, contract_matching]
  refine ⟨first, ?_⟩
  rw [contractInOrder, LinearMap.comp_apply, first, map_add, contract_last_F, contract_last_F,
    contract_pairF, contract_matching]
  norm_num

/-- **`F` first.** The pair `F`, `F*` contributes `1` in both summands. This leaves
`(e₁ + 2e₂) ⊗ (3e¹ + e²) + e₂ ⊗ e²`, whose contraction is `(3 + 2) + 1 = 6`. -/
theorem two_wires_second (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    contractPair 1 (twoWires e) =
        (1 : K) ⊗ₜ[K] onE (pairE e) + (1 : K) ⊗ₜ[K] onE (e 0 1 ⊗ₜ[K] (e 0).dualBasis 1) ∧
      contractInOrder (.next 1 (.next 0 .done)) V (twoWires e) = 6 := by
  have first : contractPair 1 (twoWires e) =
      (1 : K) ⊗ₜ[K] onE (pairE e) + (1 : K) ⊗ₜ[K] onE (e 0 1 ⊗ₜ[K] (e 0).dualBasis 1) := by
    rw [twoWires, map_add, contract_F, contract_F, contract_pairF, contract_matching]
  refine ⟨first, ?_⟩
  rw [contractInOrder, LinearMap.comp_apply, first, map_add, contract_last_E, contract_last_E,
    contract_pairE, contract_matching]
  norm_num

/-- **One sum over both labels.** The terms at `(1,1)`, `(1,2)`, `(2,1)` and `(2,2)` are `6`,
`-3`, `4 + 1 = 5` and `-2`. In every order the contraction is their sum, `6`. -/
theorem two_wires_sum (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    labelTerm e ![0, 0] (twoWires e) = 6 ∧ labelTerm e ![0, 1] (twoWires e) = -3 ∧
      labelTerm e ![1, 0] (twoWires e) = 5 ∧ labelTerm e ![1, 1] (twoWires e) = -2 ∧
      (∀ o, contractInOrder o V (twoWires e) = (6 + -3) + (5 + -2)) ∧
      (6 + -3) + (5 + -2) = (6 : K) := by
  -- The term with labels `i`, `j` multiplies four coordinates in each summand.
  have term : ∀ i j, labelTerm e ![i, j] (twoWires e) =
      (e 0).dualBasis i (e 0 0 + (2 : K) • e 0 1) *
          ((3 : K) • (e 0).dualBasis 0 + (e 0).dualBasis 1) (e 0 i) *
          ((e 1).dualBasis j (e 1 0 - e 1 1) *
            ((2 : K) • (e 1).dualBasis 0 + (e 1).dualBasis 1) (e 1 j)) +
        (e 0).dualBasis i (e 0 1) * (e 0).dualBasis 1 (e 0 i) *
          ((e 1).dualBasis j (e 1 0) * (e 1).dualBasis 0 (e 1 j)) := by
    intro i j
    rw [twoWires, map_add, labelTerm_simple, labelTerm_simple, Fin.prod_univ_two,
      Fin.prod_univ_two, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rfl
  have one : labelTerm e ![0, 0] (twoWires e) = 6 := by
    rw [term]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      dualBasis_basis, smul_eq_mul]
    norm_num
  have two : labelTerm e ![0, 1] (twoWires e) = -3 := by
    rw [term]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      dualBasis_basis, smul_eq_mul]
    norm_num
  have three : labelTerm e ![1, 0] (twoWires e) = 5 := by
    rw [term]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      dualBasis_basis, smul_eq_mul]
    norm_num
  have four : labelTerm e ![1, 1] (twoWires e) = -2 := by
    rw [term]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul,
      dualBasis_basis, smul_eq_mul]
    norm_num
  refine ⟨one, two, three, four, fun o => ?_, by norm_num⟩
  rw [contractInOrder_eq_sum o e, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [finTwoArrowEquiv_symm_apply]
  rw [one, two, three, four]

/-- **Two wires.** All three methods give `6`. -/
theorem two_wires (e : ∀ r, Module.Basis (Fin 2) K (V r)) :
    contractInOrder (.next 0 (.next 0 .done)) V (twoWires e) = 6 ∧
      contractInOrder (.next 1 (.next 0 .done)) V (twoWires e) = 6 ∧
      ∑ i : Fin 2 → Fin 2, labelTerm e i (twoWires e) = 6 := by
  refine ⟨(two_wires_first e).2, (two_wires_second e).2, ?_⟩
  rw [← contractInOrder_eq_sum (.next 0 (.next 0 .done)) e]
  obtain ⟨-, -, -, -, sum, -⟩ := two_wires_sum e
  exact (sum _).1.trans (sum (.next 0 (.next 0 .done))).2

end TwoWires

/-! ## Changing coordinates at one end only -/

/-- **The student's mistake.** The new coordinates of `v = 2e₁ + e₂` are `(2, -1)`. With the old
coordinates `(3, -1)` of `φ` the sum is `7`. The new coordinates of `φ` are `φ(f₁) = 2` and
`φ(f₂) = -1`, and with them the sum is `5 = φ(v)`. -/
theorem tail_only_error {V : Type*} [AddCommGroup V] [Module ℚ V] (e : Module.Basis (Fin 2) ℚ V) :
    let v := (2 : ℚ) • e 0 + e 1
    let φ := (3 : ℚ) • e.dualBasis 0 - e.dualBasis 1
    let f := newBasis e
    v = (2 : ℚ) • f 0 - f 1 ∧ φ v = 5 ∧
      ∑ i, f.dualBasis i v * φ (e i) = 7 ∧
      φ = (2 : ℚ) • f.dualBasis 0 - f.dualBasis 1 ∧
      ∑ i, f.dualBasis i v * φ (f i) = 5 := by
  intro v φ f
  obtain ⟨⟨f₀, f₁⟩, d₀, d₁⟩ := exercise5 e
  have vector : v = (2 : ℚ) • f 0 - f 1 := by
    simp only [v, f, f₀, f₁]
    module
  have value : φ v = 5 := by
    simp only [φ, v, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul,
      dualBasis_basis, smul_eq_mul]
    norm_num
  have covector : φ = (2 : ℚ) • f.dualBasis 0 - f.dualBasis 1 := by
    simp only [φ, f, d₀, d₁]
    module
  refine ⟨vector, value, ?_, covector, ?_⟩
  · rw [Fin.sum_univ_two, vector]
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, dualBasis_basis,
      smul_eq_mul]
    norm_num
  · -- The new coordinates of both give `2 · 2 + (-1) · (-1)`.
    rw [Fin.sum_univ_two, vector, covector]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, dualBasis_basis,
      smul_eq_mul]
    norm_num

/-! ## Contraction and composition -/

section Composition

variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A tensor in `W ⊗ V*` gives a linear map: `w ⊗ φ` sends `v` to `φ(v) w`. -/
noncomputable def toMap : W ⊗[K] Module.Dual K V →ₗ[K] V →ₗ[K] W :=
  dualTensorHom K V W ∘ₗ (TensorProduct.comm K _ _).toLinearMap

theorem toMap_simple (w : W) (φ : Module.Dual K V) (v : V) : toMap (w ⊗ₜ[K] φ) v = φ v • w := by
  simp [toMap]

/-- Contract the inner pair `V*`, `V` of `(W ⊗ V*) ⊗ (V ⊗ U*)`: move it to the end, then
evaluate. -/
noncomputable def contractInner :
    (W ⊗[K] Module.Dual K V) ⊗[K] (V ⊗[K] Module.Dual K U) →ₗ[K] W ⊗[K] Module.Dual K U :=
  contraction ∘ₗ
    LinearMap.lTensor _ (TensorProduct.comm K (Module.Dual K V) V).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
    LinearMap.lTensor _ (TensorProduct.comm K V (Module.Dual K U)).toLinearMap

theorem contractInner_simple (w : W) (φ : Module.Dual K V) (v : V) (ψ : Module.Dual K U) :
    contractInner ((w ⊗ₜ[K] φ) ⊗ₜ[K] (v ⊗ₜ[K] ψ)) = φ v • w ⊗ₜ[K] ψ :=
  contraction_simple (w ⊗ₜ[K] ψ) v φ

/-- The map determines the tensor. In bases `(w_a)` and `(u_b)`, the coefficient of `w_a ⊗ uᵇ` is
the coordinate `a` of the image of `u_b`. -/
theorem toMap_injective [FiniteDimensional K U] :
    Function.Injective (toMap : W ⊗[K] Module.Dual K U →ₗ[K] U →ₗ[K] W) := by
  classical
  let u := Module.finBasis K U
  let w := Module.Basis.ofVectorSpace K W
  have coefficient : ∀ (Z : W ⊗[K] Module.Dual K U) a b,
      (w.tensorProduct u.dualBasis).repr Z (a, b) = w.repr (toMap Z (u b)) a := by
    intro Z a b
    induction Z with
    | tmul x ψ => simp [toMap_simple, Module.Basis.tensorProduct_repr_tmul_apply]
    | add Y Z hY hZ => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hY, hZ]
  intro Y Z same
  refine (w.tensorProduct u.dualBasis).repr.injective (Finsupp.ext ?_)
  rintro ⟨a, b⟩
  rw [coefficient, coefficient, same]

/-- **Contraction is composition.** On simple tensors, both maps send `u` to `ψ(u) φ(v) w`. Both
are linear in `X` and in `Y`, and simple tensors span. No other tensor gives this map. -/
theorem contraction_composition [FiniteDimensional K U] (X : W ⊗[K] Module.Dual K V)
    (Y : V ⊗[K] Module.Dual K U) :
    toMap (contractInner (X ⊗ₜ[K] Y)) = toMap X ∘ₗ toMap Y ∧
      ∀ Z : W ⊗[K] Module.Dual K U, toMap Z = toMap X ∘ₗ toMap Y →
        Z = contractInner (X ⊗ₜ[K] Y) := by
  have composes : toMap (contractInner (X ⊗ₜ[K] Y)) = toMap X ∘ₗ toMap Y := by
    induction X with
    | tmul w φ =>
      induction Y with
      | tmul v ψ =>
        ext u
        rw [contractInner_simple, map_smul, LinearMap.smul_apply, toMap_simple,
          LinearMap.comp_apply, toMap_simple, toMap_simple, map_smul, smul_eq_mul, smul_smul,
          mul_comm]
      | add Y Y' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h', map_add,
          LinearMap.comp_add]
    | add X X' h h' => rw [TensorProduct.add_tmul, map_add, map_add, h, h', map_add,
        LinearMap.add_comp]
  exact ⟨composes, fun Z hZ => toMap_injective (hZ.trans composes.symm)⟩

end Composition

/-! ## Moving a map along a wire -/

section MoveMap

variable {V V' W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module K W]

/-- **Sliding a map.** On `w ⊗ v ⊗ ψ`, both procedures give `ψ(M v) w`. Both are linear, and
simple tensors span. -/
theorem move_map_slide (M : V →ₗ[K] V') (X : W ⊗[K] (V ⊗[K] Module.Dual K V')) :
    contraction (LinearMap.lTensor W (LinearMap.rTensor (Module.Dual K V') M) X) =
      contraction (LinearMap.lTensor W (LinearMap.lTensor V M.dualMap) X) := by
  have agree : contraction ∘ₗ LinearMap.lTensor W (LinearMap.rTensor (Module.Dual K V') M) =
      contraction ∘ₗ LinearMap.lTensor W (LinearMap.lTensor V M.dualMap) := by
    ext w v ψ
    change contraction (w ⊗ₜ[K] (M v ⊗ₜ[K] ψ)) = contraction (w ⊗ₜ[K] (v ⊗ₜ[K] (ψ ∘ₗ M)))
    rw [contraction_simple, contraction_simple]
    rfl
  exact LinearMap.congr_fun agree X

/-- **Opposite changes cancel.** Apply `φ ↦ φ ∘ N⁻¹` at the head first. By the first part,
applying `N` at the tail then has the effect of `ψ ↦ ψ ∘ N` at the head, and
`φ ∘ N⁻¹ ∘ N = φ`. -/
theorem move_map_inverse (N : V ≃ₗ[K] V) (X : W ⊗[K] (V ⊗[K] Module.Dual K V)) :
    contraction (LinearMap.lTensor W (LinearMap.rTensor _ N.toLinearMap)
      (LinearMap.lTensor W (LinearMap.lTensor V N.symm.toLinearMap.dualMap) X)) =
        contraction X := by
  rw [move_map_slide]
  congr 1
  have back : N.toLinearMap.dualMap ∘ₗ N.symm.toLinearMap.dualMap = LinearMap.id := by
    ext φ v
    simp
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, back]
  simp

/-- **Moving a map along a wire.** Both parts together. -/
theorem move_map_along_wire :
    (∀ (M : V →ₗ[K] V') (X : W ⊗[K] (V ⊗[K] Module.Dual K V')),
      contraction (LinearMap.lTensor W (LinearMap.rTensor (Module.Dual K V') M) X) =
        contraction (LinearMap.lTensor W (LinearMap.lTensor V M.dualMap) X)) ∧
    ∀ (N : V ≃ₗ[K] V) (X : W ⊗[K] (V ⊗[K] Module.Dual K V)),
      contraction (LinearMap.lTensor W (LinearMap.rTensor _ N.toLinearMap)
        (LinearMap.lTensor W (LinearMap.lTensor V N.symm.toLinearMap.dualMap) X)) =
          contraction X :=
  ⟨move_map_slide, move_map_inverse⟩

end MoveMap

end LocalMaps

/-! ## Comparing shared labels -/

section SharedLabels

open ATG.Tensor.ExactNetwork (flattenA rank_flattenA_sharedLabel)
open ATG.Exercises.ExactNetwork (rank_add_le)

variable {K : Type} [Field K]

/-- The flattening at the first site of a tensor in `K^q ⊗ K^q ⊗ K^q`. -/
noncomputable def flattenFirst {q : ℕ} (T : ⨂[K] _ : Fin 3, (Fin q → K)) :
    Matrix (Fin q) (Fin q × Fin q) K :=
  flattenA fun i j k => coefficient i j k T

/-- The flattening of `u ⊗ v ⊗ w` has the entries `uᵢ (vⱼ wₖ)`. It is a column times a row. -/
theorem rank_flattenFirst_simple {q : ℕ} (u : Fin 3 → Fin q → K) :
    (flattenFirst (PiTensorProduct.tprod K u)).rank ≤ 1 := by
  have factor : flattenFirst (PiTensorProduct.tprod K u) =
      Matrix.vecMulVec (u 0) (fun jk : Fin q × Fin q => u 1 jk.1 * u 2 jk.2) := by
    ext i jk
    simp [flattenFirst, flattenA, coefficient, Fin.prod_univ_three, Matrix.vecMulVec_apply,
      mul_assoc]
  rw [factor]
  exact Matrix.rank_vecMulVec_le _ _

/-- Flattening is linear, and the rank of a sum is at most the sum of the ranks. So a sum of `p`
simple tensors has a flattening of rank at most `p`. -/
theorem rank_flattenFirst_sum {p q : ℕ} (u : Fin p → Fin 3 → Fin q → K) :
    (flattenFirst (∑ i, PiTensorProduct.tprod K (u i))).rank ≤ p := by
  induction p with
  | zero =>
    have zero : flattenFirst (∑ i : Fin 0, PiTensorProduct.tprod K (u i)) = 0 := by
      ext i jk
      simp [flattenFirst, flattenA]
    rw [zero, Matrix.rank_zero]
  | succ p ih =>
    have split : flattenFirst (∑ i, PiTensorProduct.tprod K (u i)) =
        flattenFirst (∑ i : Fin p, PiTensorProduct.tprod K (u i.castSucc)) +
          flattenFirst (PiTensorProduct.tprod K (u (Fin.last p))) := by
      ext i jk
      simp only [flattenFirst, flattenA, Matrix.add_apply]
      rw [Fin.sum_univ_castSucc, map_add]
    rw [split]
    exact (rank_add_le _ _).trans (add_le_add (ih _) (rank_flattenFirst_simple _))

/-- **Comparing shared labels.** If `q ≤ p`, each site keeps the first `q` basis vectors and sends
the others to zero. Conversely, a restriction writes `Δ₃(q)` as a sum of `p` simple tensors, so
its flattening has rank at most `p`. That rank is `q`. The book assumes `p, q ≥ 1`, which is not
needed. -/
theorem shared_label_restriction_iff (p q : ℕ) :
    restriction (sharedLabelTensor K q) (sharedLabelTensor K p) ↔ q ≤ p := by
  constructor
  · rintro ⟨A, image⟩
    rw [shared_label_image_sum] at image
    have rank : (flattenFirst (sharedLabelTensor K q)).rank = q := by
      have same : flattenFirst (sharedLabelTensor K q) =
          flattenA (ATG.Tensor.ExactNetwork.sharedLabel (K := K) q) := by
        ext i jk
        exact coefficient_sharedLabelTensor q i jk.1 jk.2
      rw [same, rank_flattenA_sharedLabel]
    rw [← rank, image]
    exact rank_flattenFirst_sum fun i s => A s (Pi.single i 1)
  · intro h
    -- The map reads the first `q` coordinates.
    let keep : (Fin p → K) →ₗ[K] (Fin q → K) := LinearMap.funLeft K K (Fin.castLE h)
    have kept : ∀ i : Fin q, keep (Pi.single (Fin.castLE h i) 1) = Pi.single i 1 := by
      intro i
      ext j
      simp [keep, LinearMap.funLeft_apply, Pi.single_apply, Fin.castLE_inj]
    have dropped : ∀ i ∉ Set.range (Fin.castLE h), keep (Pi.single i 1) = 0 := by
      intro i hi
      ext j
      have : Fin.castLE h j ≠ i := fun equal => hi ⟨j, equal⟩
      simp [keep, LinearMap.funLeft_apply, this]
    refine ⟨fun _ => keep, ?_⟩
    rw [shared_label_image_sum, sharedLabelTensor]
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
    · intro i hi
      exact MultilinearMap.map_coord_zero _ 0 (dropped i hi)
    · intro i
      simp only [kept]

end SharedLabels

end ATG.Exercises.ChapterTwo
