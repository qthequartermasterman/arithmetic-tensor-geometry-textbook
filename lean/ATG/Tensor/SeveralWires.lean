import ATG.Tensor.LocalMaps
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Contracting several wires

This continues `ATG.Tensor.LocalMaps`, following the end of the first section of
chapter 2:

1. To contract one dual pair among several, move it to the end and evaluate. On a
   simple tensor this multiplies the rest by a scalar. Scalars commute, so all
   orders give the same result. Multiplying out one coordinate sum per wire gives a
   single sum over the labels of all the wires.
2. The triangle formula of chapter 1 contracts three dual pairs. In matching dual
   bases, a term survives only if the labels at the two ends of each wire agree.
3. A change of basis acts by `P⁻¹` at the tail of a wire and by `P` at its head.
   The two matrices cancel in the sum over the wire.

The manuscript checks several wires on simple tensors `v r ⊗ φ r`. Here each pair may
hold any element of `V r ⊗ (V r)*`, and `pair_label_sum` extends the one-wire
calculation to it by linearity. An order of contraction is a value of
`ContractionOrder m`: a first pair, then an order for the rest. As in `LocalMaps`,
output spaces may be infinite dimensional and `m` may be zero.

These proofs are written for this book and use Mathlib; no OpenAI code is adapted here.
In `openai/math` at revision 25d68c0, networks are written in coordinates and their
contraction is defined as the sum over wire labels, so the statements about dual pairs
have no counterpart there. The closest result is
`OAI.LinearAlgebra.SpectralBooks.PortGraph.contraction_eq_wiring` in
`OAI/LinearAlgebra/SpectralBooks/PortWiring.lean`. It is a coordinate form, for any
graph, of the step in `triangle_contraction` that drops terms whose labels disagree.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.LocalMaps

variable {K : Type*} [Field K]

/-! ## Several dual pairs -/

section SeveralWires

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The tensor product of the dual pairs `V r ⊗ (V r)*`, one for each wire `r`. -/
abbrev DualPairs (K : Type*) [Field K] {m : ℕ} (V : Fin m → Type*)
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] : Type _ :=
  ⨂[K] r, (V r ⊗[K] Module.Dual K (V r))

section OnePair

variable {m : ℕ} {V : Fin (m + 1) → Type*}
  [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]

/-- Reorder the factors so that pair `p` comes last. -/
noncomputable def isolatePair (p : Fin (m + 1)) :
    W ⊗[K] DualPairs K V →ₗ[K]
      (W ⊗[K] DualPairs K (fun r => V (p.succAbove r))) ⊗[K]
        (V p ⊗[K] Module.Dual K (V p)) :=
  (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ LinearMap.lTensor W
    (PiTensorProduct.lift (LinearMap.uncurryMid p
      { toFun := fun x => ((TensorProduct.mk K
            (DualPairs K (fun r => V (p.succAbove r))) _).flip x).compMultilinearMap
              (PiTensorProduct.tprod K)
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }))

theorem isolatePair_simple (p : Fin (m + 1)) (w : W)
    (x : ∀ r, V r ⊗[K] Module.Dual K (V r)) :
    isolatePair p (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      (w ⊗ₜ[K] PiTensorProduct.tprod K (fun r => x (p.succAbove r))) ⊗ₜ[K] x p := by
  simp [isolatePair]
  rfl

/-- Contract pair `p` and keep the others: move it to the end, then evaluate. -/
noncomputable def contractPair (p : Fin (m + 1)) :
    W ⊗[K] DualPairs K V →ₗ[K] W ⊗[K] DualPairs K (fun r => V (p.succAbove r)) :=
  contraction ∘ₗ isolatePair p

/-- Contracting one pair removes it and multiplies the rest by a scalar. For the pair
`v ⊗ φ` this scalar is `φ v`. -/
theorem contractPair_simple (p : Fin (m + 1)) (w : W)
    (x : ∀ r, V r ⊗[K] Module.Dual K (V r)) :
    contractPair p (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      (contractRight K (V p) (x p) • w) ⊗ₜ[K]
        PiTensorProduct.tprod K (fun r => x (p.succAbove r)) := by
  rw [contractPair, LinearMap.comp_apply, isolatePair_simple]
  simp [contraction, TensorProduct.smul_tmul']

end OnePair

/-- An order in which to contract `m` pairs: choose the first one, then an order for
the pairs that remain. -/
inductive ContractionOrder : ℕ → Type
  | done : ContractionOrder 0
  | next {m : ℕ} (p : Fin (m + 1)) (rest : ContractionOrder m) : ContractionOrder (m + 1)

/-- Contract all pairs, one at a time, in the given order. -/
noncomputable def contractInOrder : {m : ℕ} → ContractionOrder m → (V : Fin m → Type*) →
    [∀ r, AddCommGroup (V r)] → [∀ r, Module K (V r)] → W ⊗[K] DualPairs K V →ₗ[K] W
  | _, .done, _, _, _ => (TensorProduct.rid K W).toLinearMap ∘ₗ
      LinearMap.lTensor W (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap
  | _, .next p rest, V, _, _ =>
      contractInOrder rest (fun r => V (p.succAbove r)) ∘ₗ contractPair p

/-- After all steps, the scalars from the separate pairs have been multiplied. The
order has disappeared, because scalars commute. -/
theorem contractInOrder_simple {m : ℕ} (o : ContractionOrder m) (V : Fin m → Type*)
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] (w : W)
    (x : ∀ r, V r ⊗[K] Module.Dual K (V r)) :
    contractInOrder o V (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      (∏ r, contractRight K (V r) (x r)) • w := by
  induction o generalizing w with
  | done => simp [contractInOrder]
  | next p rest ih =>
    rw [contractInOrder, LinearMap.comp_apply, contractPair_simple, ih, smul_smul,
      Fin.prod_univ_succAbove _ p, mul_comm]

variable {m : ℕ} {V : Fin m → Type*} [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]
  {ι : Fin m → Type*} [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)]

/-- The term of the coordinate sum with label `i r` on wire `r`. It applies
`e^{i r} ⊗ ev_{e_{i r}}` to each pair and multiplies the scalars into `W`. -/
noncomputable def labelTerm (e : ∀ r, Module.Basis (ι r) K (V r)) (i : ∀ r, ι r) :
    W ⊗[K] DualPairs K V →ₗ[K] W :=
  (TensorProduct.rid K W).toLinearMap ∘ₗ LinearMap.lTensor W
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap
      (fun r => (TensorProduct.lid K K).toLinearMap ∘ₗ
        TensorProduct.map ((e r).dualBasis (i r)) (Module.Dual.eval K (V r) (e r (i r))))))

theorem labelTerm_simple (e : ∀ r, Module.Basis (ι r) K (V r)) (i : ∀ r, ι r) (w : W)
    (x : ∀ r, V r ⊗[K] Module.Dual K (V r)) :
    labelTerm e i (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      (∏ r, TensorProduct.lid K K (TensorProduct.map ((e r).dualBasis (i r))
        (Module.Dual.eval K (V r) (e r (i r))) (x r))) • w := by
  simp [labelTerm]

/-- For one pair, the sum over the labels is evaluation. This is the calculation
`dual_basis_sum` used for a single wire, extended linearly. -/
theorem pair_label_sum {V ι : Type*} [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι K V) (x : V ⊗[K] Module.Dual K V) :
    ∑ i, TensorProduct.lid K K (TensorProduct.map (e.dualBasis i)
      (Module.Dual.eval K V (e i)) x) = contractRight K V x := by
  induction x with
  | tmul v φ =>
    simpa only [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul,
      Module.Dual.eval_apply, contractRight_apply] using dual_basis_sum e v φ
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- In every order, contracting the pairs gives the sum over all wire labels. -/
theorem contractInOrder_eq_sum (o : ContractionOrder m)
    (e : ∀ r, Module.Basis (ι r) K (V r)) (X : W ⊗[K] DualPairs K V) :
    contractInOrder o V X = ∑ i : ∀ r, ι r, labelTerm e i X := by
  have agree : (contractInOrder o V : W ⊗[K] DualPairs K V →ₗ[K] W) =
      ∑ i : ∀ r, ι r, labelTerm e i := by
    apply TensorProduct.ext
    ext w x
    change contractInOrder o V (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      (∑ i : ∀ r, ι r, labelTerm e i) (w ⊗ₜ[K] PiTensorProduct.tprod K x)
    rw [contractInOrder_simple, LinearMap.sum_apply]
    simp only [labelTerm_simple]
    rw [← Finset.sum_smul]
    congr 1
    calc ∏ r, contractRight K (V r) (x r)
        = ∏ r, ∑ j, TensorProduct.lid K K (TensorProduct.map ((e r).dualBasis j)
            (Module.Dual.eval K (V r) (e r j)) (x r)) :=
          Finset.prod_congr rfl fun r _ => (pair_label_sum (e r) (x r)).symm
      _ = _ := Fintype.prod_sum _
  rw [agree, LinearMap.sum_apply]

omit [∀ r, Fintype (ι r)] [∀ r, DecidableEq (ι r)] in
/-- The order does not matter. On simple tensors two orders multiply the same scalars, and
simple tensors span. No basis is chosen. -/
theorem contractInOrder_order (o o' : ContractionOrder m) (X : W ⊗[K] DualPairs K V) :
    contractInOrder o V X = contractInOrder o' V X := by
  have agree : (contractInOrder o V : W ⊗[K] DualPairs K V →ₗ[K] W) = contractInOrder o' V := by
    apply TensorProduct.ext
    ext w x
    change contractInOrder o V (w ⊗ₜ[K] PiTensorProduct.tprod K x) =
      contractInOrder o' V (w ⊗ₜ[K] PiTensorProduct.tprod K x)
    rw [contractInOrder_simple, contractInOrder_simple]
  rw [agree]

/-- **Contracting several wires.** The order does not matter, and the result is the
sum over the labels of all the wires, in any choice of bases. -/
theorem several_wires (X : W ⊗[K] DualPairs K V) :
    (∀ o o' : ContractionOrder m, contractInOrder o V X = contractInOrder o' V X) ∧
      ∀ (e : ∀ r, Module.Basis (ι r) K (V r)) (o : ContractionOrder m),
        contractInOrder o V X = ∑ i : ∀ r, ι r, labelTerm e i X :=
  ⟨fun o o' => contractInOrder_order o o' X, fun e o => contractInOrder_eq_sum o e X⟩

end SeveralWires

/-! ## The triangle of chapter 1 -/

section Triangle

section Gather

variable {P : Fin 3 → Type*} [∀ r, AddCommGroup (P r)] [∀ r, Module K (P r)]

/-- The family with entries `x`, `y` and `z`. -/
def triple (x : P 0) (y : P 1) (z : P 2) : ∀ r, P r
  | 0 => x
  | 1 => y
  | 2 => z

omit [∀ r, Module K (P r)] in
theorem triple_eq_update_zero (x : P 0) (y : P 1) (z : P 2) :
    triple x y z = Function.update (triple 0 y z) 0 x := by
  funext r; fin_cases r <;> simp [triple]

omit [∀ r, Module K (P r)] in
theorem triple_eq_update_one (x : P 0) (y : P 1) (z : P 2) :
    triple x y z = Function.update (triple x 0 z) 1 y := by
  funext r; fin_cases r <;> simp [triple]

omit [∀ r, Module K (P r)] in
theorem triple_eq_update_two (x : P 0) (y : P 1) (z : P 2) :
    triple x y z = Function.update (triple x y 0) 2 z := by
  funext r; fin_cases r <;> simp [triple]

/-- Write a product of three factors as a product over `Fin 3`. -/
noncomputable def toTriple : (P 0 ⊗[K] P 1) ⊗[K] P 2 →ₗ[K] ⨂[K] r, P r :=
  TensorProduct.lift (TensorProduct.lift (LinearMap.mk₂ K
    (fun x y =>
      { toFun := fun z => PiTensorProduct.tprod K (triple x y z)
        map_add' := fun z z' => by
          rw [triple_eq_update_two x y (z + z'), triple_eq_update_two x y z,
            triple_eq_update_two x y z', MultilinearMap.map_update_add]
        map_smul' := fun c z => by
          rw [triple_eq_update_two x y (c • z), triple_eq_update_two x y z,
            MultilinearMap.map_update_smul, RingHom.id_apply] })
    (fun x x' y => by
      ext z
      change PiTensorProduct.tprod K _ = PiTensorProduct.tprod K _ + PiTensorProduct.tprod K _
      rw [triple_eq_update_zero (x + x'), triple_eq_update_zero x, triple_eq_update_zero x',
        MultilinearMap.map_update_add])
    (fun c x y => by
      ext z
      change PiTensorProduct.tprod K _ = c • PiTensorProduct.tprod K _
      rw [triple_eq_update_zero (c • x), triple_eq_update_zero x,
        MultilinearMap.map_update_smul])
    (fun x y y' => by
      ext z
      change PiTensorProduct.tprod K _ = PiTensorProduct.tprod K _ + PiTensorProduct.tprod K _
      rw [triple_eq_update_one x (y + y'), triple_eq_update_one x y, triple_eq_update_one x y',
        MultilinearMap.map_update_add])
    (fun c x y => by
      ext z
      change PiTensorProduct.tprod K _ = c • PiTensorProduct.tprod K _
      rw [triple_eq_update_one x (c • y), triple_eq_update_one x y,
        MultilinearMap.map_update_smul])))

theorem toTriple_simple (x : P 0) (y : P 1) (z : P 2) :
    toTriple ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = PiTensorProduct.tprod K (triple x y z) :=
  rfl

end Gather

variable {E : Fin 3 → Type*} [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)]
  {OA OB OC : Type*} [AddCommGroup OA] [Module K OA] [AddCommGroup OB] [Module K OB]
  [AddCommGroup OC] [Module K OC]

/-- Reorder the factors of three site tensors: the outputs first, then the dual pair of
each wire. Wires `0`, `1` and `2` are the manuscript's `AB`, `AC` and `BC`. A site has the
wire space at the tail of an edge and its dual at the head. -/
noncomputable def gatherTriangle :
    (OA ⊗[K] (E 0 ⊗[K] E 1)) ⊗[K]
      ((OB ⊗[K] (Module.Dual K (E 0) ⊗[K] E 2)) ⊗[K]
        (OC ⊗[K] (Module.Dual K (E 1) ⊗[K] Module.Dual K (E 2)))) →ₗ[K]
      (OA ⊗[K] (OB ⊗[K] OC)) ⊗[K] DualPairs K E :=
  LinearMap.lTensor _
      (toTriple (P := fun r => E r ⊗[K] Module.Dual K (E r)) ∘ₗ
        LinearMap.rTensor _ (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
        (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
        LinearMap.lTensor _ (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap) ∘ₗ
    (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap ∘ₗ
    LinearMap.lTensor _ (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap

theorem gatherTriangle_simple (u : OA) (v : OB) (w : OC) (x : E 0) (y : E 1) (z : E 2)
    (ξ : Module.Dual K (E 0)) (η : Module.Dual K (E 1)) (ζ : Module.Dual K (E 2)) :
    gatherTriangle ((u ⊗ₜ[K] (x ⊗ₜ[K] y)) ⊗ₜ[K]
        ((v ⊗ₜ[K] (ξ ⊗ₜ[K] z)) ⊗ₜ[K] (w ⊗ₜ[K] (η ⊗ₜ[K] ζ)))) =
      (u ⊗ₜ[K] (v ⊗ₜ[K] w)) ⊗ₜ[K] PiTensorProduct.tprod K
        (triple (P := fun r => E r ⊗[K] Module.Dual K (E r))
          (x ⊗ₜ[K] ξ) (y ⊗ₜ[K] η) (z ⊗ₜ[K] ζ)) :=
  rfl

end Triangle

section TriangleFormula

open ATG.Tensor.ExactNetwork (contract)

variable {K : Type} [Field K] {E : Fin 3 → Type*} [∀ r, AddCommGroup (E r)]
  [∀ r, Module K (E r)] {OA OB OC : Type*} [AddCommGroup OA] [Module K OA]
  [AddCommGroup OB] [Module K OB] [AddCommGroup OC] [Module K OC]
  {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {L : Fin 3 → Type} [∀ r, Fintype (L r)] [∀ r, DecidableEq (L r)]

/-- The tensor at `A`, with the tails of the wires `AB` and `AC`. -/
noncomputable def siteA (ρ : Module.Basis A K OA) (e : ∀ r, Module.Basis (L r) K (E r))
    (a : Matrix A (L 0 × L 1) K) : OA ⊗[K] (E 0 ⊗[K] E 1) :=
  ∑ i, ∑ x, ∑ y, a i (x, y) • ρ i ⊗ₜ[K] (e 0 x ⊗ₜ[K] e 1 y)

/-- The tensor at `B`, with the head of the wire `AB` and the tail of `BC`. -/
noncomputable def siteB (σ : Module.Basis B K OB) (e : ∀ r, Module.Basis (L r) K (E r))
    (b : Matrix B (L 0 × L 2) K) : OB ⊗[K] (Module.Dual K (E 0) ⊗[K] E 2) :=
  ∑ j, ∑ x, ∑ z, b j (x, z) • σ j ⊗ₜ[K] ((e 0).dualBasis x ⊗ₜ[K] e 2 z)

/-- The tensor at `C`, with the heads of the wires `AC` and `BC`. -/
noncomputable def siteC (τ : Module.Basis C K OC) (e : ∀ r, Module.Basis (L r) K (E r))
    (c : Matrix C (L 1 × L 2) K) :
    OC ⊗[K] (Module.Dual K (E 1) ⊗[K] Module.Dual K (E 2)) :=
  ∑ k, ∑ y, ∑ z, c k (y, z) • τ k ⊗ₜ[K] ((e 1).dualBasis y ⊗ₜ[K] (e 2).dualBasis z)

/-- Contracting one term of the expansion multiplies it by three evaluations. The
result is zero unless the labels at the two ends of every wire agree. -/
theorem contract_triangle_term (o : ContractionOrder 3)
    (e : ∀ r, Module.Basis (L r) K (E r)) (u : OA) (v : OB) (w : OC)
    (x x' : L 0) (y y' : L 1) (z z' : L 2) :
    contractInOrder o E (gatherTriangle ((u ⊗ₜ[K] (e 0 x ⊗ₜ[K] e 1 y)) ⊗ₜ[K]
        ((v ⊗ₜ[K] ((e 0).dualBasis x' ⊗ₜ[K] e 2 z)) ⊗ₜ[K]
          (w ⊗ₜ[K] ((e 1).dualBasis y' ⊗ₜ[K] (e 2).dualBasis z'))))) =
      ((if x = x' then 1 else 0) * (if y = y' then 1 else 0) *
        (if z = z' then 1 else 0) : K) • u ⊗ₜ[K] (v ⊗ₜ[K] w) := by
  rw [gatherTriangle_simple, contractInOrder_simple, Fin.prod_univ_three]
  simp [triple, Finsupp.single_apply]

/-- Finite sums over the three outputs and the three wires can be reordered. -/
theorem sum_reorder {M A B C X Y Z : Type*} [AddCommMonoid M] [Fintype A] [Fintype B]
    [Fintype C] [Fintype X] [Fintype Y] [Fintype Z] (f : A → B → C → X → Y → Z → M) :
    ∑ k, ∑ y, ∑ z, ∑ j, ∑ x, ∑ i, f i j k x y z =
      ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z, f i j k x y z := by
  have left : ∑ k, ∑ y, ∑ z, ∑ j, ∑ x, ∑ i, f i j k x y z =
      ∑ p : C × Y × Z × B × X × A,
        f p.2.2.2.2.2 p.2.2.2.1 p.1 p.2.2.2.2.1 p.2.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  have right : ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z, f i j k x y z =
      ∑ p : A × B × C × X × Y × Z,
        f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [left, right]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2, p.2.2.2.1, p.1, p.2.2.2.2.1, p.2.1, p.2.2.1)
      invFun := fun p => (p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.1, p.2.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- **The triangle of chapter 1.** Contracting the three dual pairs, in any order,
gives the tensor whose coordinates are the chapter 1 contraction. -/
theorem triangle_contraction (o : ContractionOrder 3) (ρ : Module.Basis A K OA)
    (σ : Module.Basis B K OB) (τ : Module.Basis C K OC)
    (e : ∀ r, Module.Basis (L r) K (E r)) (a : Matrix A (L 0 × L 1) K)
    (b : Matrix B (L 0 × L 2) K) (c : Matrix C (L 1 × L 2) K) :
    contractInOrder o E (gatherTriangle (siteA ρ e a ⊗ₜ[K] (siteB σ e b ⊗ₜ[K] siteC τ e c))) =
      ∑ i, ∑ j, ∑ k, contract a b c i j k • ρ i ⊗ₜ[K] (σ j ⊗ₜ[K] τ k) := by
  -- Expand, contract every term, and keep the terms whose labels match.
  simp only [siteA, siteB, siteC, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_sum, map_smul,
    contract_triangle_term, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, one_smul,
    smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul]
  -- What is left is the chapter 1 sum, with its finite sums in another order.
  rw [sum_reorder (fun i j k x y z =>
    (c k (y, z) * b j (x, z) * a i (x, y)) • ρ i ⊗ₜ[K] (σ j ⊗ₜ[K] τ k))]
  simp only [contract, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  ring

end TriangleFormula

/-! ## Changing the basis of a wire -/

section BasisChange

variable {V S R ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
  [AddCommGroup R] [Module K R] [Fintype ι] [DecidableEq ι]

/-- **Changing the basis of a wire.** If `f j = Σᵢ P i j • e i`, the coordinates at the
tail change by `P⁻¹` and those at the head by `P`, and the sum over the wire is unchanged. -/
theorem tail_head_basis_change (e f : Module.Basis ι K V) (P : Matrix ι ι K)
    (hP : ∀ j, f j = ∑ i, P i j • e i) (s s' : ι → S) (r r' : ι → R)
    (tail : ∑ i, s i ⊗ₜ[K] e i = ∑ j, s' j ⊗ₜ[K] f j)
    (head : ∑ i, r i ⊗ₜ[K] e.dualBasis i = ∑ j, r' j ⊗ₜ[K] f.dualBasis j) :
    (∀ j, s' j = ∑ i, P⁻¹ j i • s i) ∧ (∀ j, r' j = ∑ i, P i j • r i) ∧
      ∑ j, s' j ⊗ₜ[K] r' j = ∑ i, s i ⊗ₜ[K] r i := by
  have hPe : P = e.toMatrix f := by
    ext i j
    simp [Module.Basis.toMatrix_apply, hP, Finsupp.single_apply]
  -- `P` relates two bases, so it is invertible, and its inverse expresses `e` in `f`.
  have cancel : P * f.toMatrix e = 1 := by rw [hPe, Module.Basis.toMatrix_mul_toMatrix_flip]
  have hinv : P⁻¹ = f.toMatrix e := Matrix.inv_eq_right_inv cancel
  have tail' : ∀ j, s' j = ∑ i, P⁻¹ j i • s i := by
    intro j
    have := congrArg (TensorProduct.rid K S ∘ LinearMap.lTensor S (f.coord j)) tail
    simpa [hinv, Module.Basis.toMatrix_apply, Finsupp.single_apply] using this.symm
  have head' : ∀ j, r' j = ∑ i, P i j • r i := by
    intro j
    have := congrArg (TensorProduct.rid K R ∘
      LinearMap.lTensor R (Module.Dual.eval K V (f j))) head
    simpa [hPe, Module.Basis.toMatrix_apply, Finsupp.single_apply] using this.symm
  refine ⟨tail', head', ?_⟩
  calc ∑ j, s' j ⊗ₜ[K] r' j
      = ∑ i, ∑ l, (∑ j, P l j * P⁻¹ j i) • s i ⊗ₜ[K] r l := by
        simp only [tail', head', TensorProduct.sum_tmul, TensorProduct.tmul_sum,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, Finset.smul_sum, smul_smul,
          Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i, s i ⊗ₜ[K] r i := by
        have entry : ∀ l i, ∑ j, P l j * P⁻¹ j i = if l = i then 1 else 0 := by
          intro l i
          rw [← Matrix.mul_apply, hinv, cancel, Matrix.one_apply]
        simp [entry]

end BasisChange

end ATG.Tensor.LocalMaps
