import ATG.Tensor.ExactNetwork
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two

/-!
# Local maps, restriction and contraction

These are the basis-free counterparts of the coordinate networks in
`ATG.Tensor.ExactNetwork`. The arguments follow chapter 2:

1. A restriction applies one linear map at each site. Two successive product maps
   agree with the product of the composites on every simple tensor. Simple tensors
   span, so the maps agree everywhere and restriction is transitive.
2. Local maps act on the shared label one summand at a time. Two summands can
   be sent to the same tensor, and in characteristic two they then cancel.
3. Contracting `V` against its dual is evaluation. Expanding a vector in any
   basis computes the same value, first on simple tensors and then by linearity.

`K` is any field. Results that hold without a finite-dimensionality or `d ≥ 1`
assumption are stated without it; the manuscript's statements are special cases.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.LocalMaps

variable {K : Type*} [Field K]

/-! ## Restriction -/

section Restriction

variable {d : ℕ} {U V W : Fin d → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- `restriction t s` says that `t` is a restriction of `s`: some linear maps
`A i : U i → V i`, one at each site, send `s` to `t`. They need not be injective or
surjective. -/
def restriction (t : ⨂[K] i, V i) (s : ⨂[K] i, U i) : Prop :=
  ∃ A : ∀ i, U i →ₗ[K] V i, t = PiTensorProduct.map A s

/-- On a simple tensor, the product map applies each local map to its factor. -/
theorem product_map_simple (A : ∀ i, U i →ₗ[K] V i) (u : ∀ i, U i) :
    PiTensorProduct.map A (PiTensorProduct.tprod K u) =
      PiTensorProduct.tprod K (fun i => A i (u i)) :=
  PiTensorProduct.map_tprod A u

/-- Applying the maps `A i` and then the maps `B i` is the same as applying the
composites `B i ∘ A i`. Both sides are linear, so it is enough to compare them on
simple tensors, which span. -/
theorem product_map_comp (B : ∀ i, V i →ₗ[K] W i) (A : ∀ i, U i →ₗ[K] V i)
    (s : ⨂[K] i, U i) :
    PiTensorProduct.map B (PiTensorProduct.map A s) =
      PiTensorProduct.map (fun i => B i ∘ₗ A i) s := by
  have agree : PiTensorProduct.map B ∘ₗ PiTensorProduct.map A =
      PiTensorProduct.map (fun i => B i ∘ₗ A i) := by
    apply PiTensorProduct.ext
    ext u
    change PiTensorProduct.map B (PiTensorProduct.map A (PiTensorProduct.tprod K u)) =
      PiTensorProduct.map (fun i => B i ∘ₗ A i) (PiTensorProduct.tprod K u)
    rw [product_map_simple, product_map_simple, product_map_simple]
    rfl
  exact LinearMap.congr_fun agree s

/-- **Restriction is transitive.** The composites of the local maps witness it. -/
theorem restriction_trans {s : ⨂[K] i, U i} {t : ⨂[K] i, V i} {r : ⨂[K] i, W i}
    (hts : restriction t s) (hrt : restriction r t) : restriction r s := by
  obtain ⟨A, rfl⟩ := hts
  obtain ⟨B, rfl⟩ := hrt
  exact ⟨fun i => B i ∘ₗ A i, product_map_comp B A s⟩

end Restriction

/-! ## Local maps applied to a shared label -/

section SharedLabel

/-- The shared label `Σᵢ eᵢ ⊗ eᵢ ⊗ eᵢ` as an element of a tensor product of three
copies of `K^q`. -/
noncomputable def sharedLabelTensor (K : Type*) [Field K] (q : ℕ) :
    ⨂[K] _ : Fin 3, (Fin q → K) :=
  ∑ i : Fin q, PiTensorProduct.tprod K (fun _ => (Pi.single i 1 : Fin q → K))

/-- The linear map that reads the `(i, j, k)` coefficient of a three-site tensor. On
a simple tensor it multiplies the coordinates `uᵢ`, `vⱼ` and `wₖ`. -/
noncomputable def coefficient {q : ℕ} (i j k : Fin q) :
    (⨂[K] _ : Fin 3, (Fin q → K)) →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin 3) K).compLinearMap
    (fun site => LinearMap.proj (![i, j, k] site)))

/-- The coefficients of `sharedLabelTensor` are those of the coordinate
definition used in chapter 1. -/
theorem coefficient_sharedLabelTensor {K : Type} [Field K] (q : ℕ) (i j k : Fin q) :
    coefficient i j k (sharedLabelTensor K q) =
      ATG.Tensor.ExactNetwork.sharedLabel q i j k := by
  rw [ATG.Tensor.ExactNetwork.sharedLabel_eq_sum]
  simp [coefficient, sharedLabelTensor, Fin.prod_univ_three]

variable {V : Fin 3 → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]

/-- Local maps act on each of the `q` summands separately. The maps `A 0`, `A 1`
and `A 2` are the manuscript's `A`, `B` and `C`. -/
theorem shared_label_image_sum (q : ℕ) (A : ∀ s, (Fin q → K) →ₗ[K] V s) :
    PiTensorProduct.map A (sharedLabelTensor K q) =
      ∑ i : Fin q, PiTensorProduct.tprod K (fun s => A s (Pi.single i 1)) := by
  rw [sharedLabelTensor, map_sum]
  exact Finset.sum_congr rfl fun i _ => product_map_simple A _

variable {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]

/-- If all three maps send both basis vectors of `K²` to `v`, the two summands
become equal and add up to `2 v ⊗ v ⊗ v`. -/
theorem shared_label_collapse (A : Fin 3 → (Fin 2 → K) →ₗ[K] V₀) (v : V₀)
    (h : ∀ s i, A s (Pi.single i 1) = v) :
    PiTensorProduct.map A (sharedLabelTensor K 2) =
      (2 : K) • PiTensorProduct.tprod K (fun _ : Fin 3 => v) := by
  rw [shared_label_image_sum]
  simp only [h, Fin.sum_univ_two]
  rw [two_smul]

/-- In characteristic two, the two equal summands cancel. -/
theorem shared_label_cancel [CharP K 2] (A : Fin 3 → (Fin 2 → K) →ₗ[K] V₀) (v : V₀)
    (h : ∀ s i, A s (Pi.single i 1) = v) :
    PiTensorProduct.map A (sharedLabelTensor K 2) = 0 := by
  rw [shared_label_collapse A v h, CharTwo.two_eq_zero, zero_smul]

/-- **A shared label after local maps.** The general formula, the example in which
both labels are sent to `v`, and its cancellation in characteristic two. -/
theorem shared_label_image :
    (∀ (q : ℕ) (A : ∀ s, (Fin q → K) →ₗ[K] V s),
      PiTensorProduct.map A (sharedLabelTensor K q) =
        ∑ i : Fin q, PiTensorProduct.tprod K (fun s => A s (Pi.single i 1))) ∧
    (∀ (A : Fin 3 → (Fin 2 → K) →ₗ[K] V₀) (v : V₀),
      (∀ s i, A s (Pi.single i 1) = v) →
        PiTensorProduct.map A (sharedLabelTensor K 2) =
            (2 : K) • PiTensorProduct.tprod K (fun _ : Fin 3 => v) ∧
          (CharP K 2 → PiTensorProduct.map A (sharedLabelTensor K 2) = 0)) :=
  ⟨shared_label_image_sum, fun A v h =>
    ⟨shared_label_collapse A v h, fun _ => shared_label_cancel A v h⟩⟩

end SharedLabel

/-! ## Contraction of a dual pair -/

section Contraction

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Contraction evaluates the covector on the vector: `w ⊗ v ⊗ φ ↦ φ(v) w`. -/
noncomputable def contraction : W ⊗[K] (V ⊗[K] Module.Dual K V) →ₗ[K] W :=
  (TensorProduct.rid K W).toLinearMap ∘ₗ LinearMap.lTensor W (contractRight K V)

theorem contraction_simple (w : W) (v : V) (φ : Module.Dual K V) :
    contraction (w ⊗ₜ[K] (v ⊗ₜ[K] φ)) = φ v • w := by
  simp [contraction]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinate sum `Σᵢ (1 ⊗ eⁱ ⊗ ev_{eᵢ})`, where `(eⁱ)` is the basis dual to
`(eᵢ)` and `ev_{eᵢ}(φ) = φ(eᵢ)`. The scalar factors are multiplied into `W`. -/
noncomputable def basisContraction (e : Module.Basis ι K V) :
    W ⊗[K] (V ⊗[K] Module.Dual K V) →ₗ[K] W :=
  ∑ i, (TensorProduct.rid K W).toLinearMap ∘ₗ LinearMap.lTensor W
    ((TensorProduct.lid K K).toLinearMap ∘ₗ
      TensorProduct.map (e.dualBasis i) (Module.Dual.eval K V (e i)))

theorem basisContraction_simple (e : Module.Basis ι K V) (w : W) (v : V)
    (φ : Module.Dual K V) :
    basisContraction e (w ⊗ₜ[K] (v ⊗ₜ[K] φ)) = (∑ i, e.dualBasis i v * φ (e i)) • w := by
  simp [basisContraction, Finset.sum_smul]

/-- The coordinate sum evaluates `φ` on the expansion of `v` in the basis. -/
theorem dual_basis_sum (e : Module.Basis ι K V) (v : V) (φ : Module.Dual K V) :
    ∑ i, e.dualBasis i v * φ (e i) = φ v := by
  calc ∑ i, e.dualBasis i v * φ (e i) = φ (∑ i, e.dualBasis i v • e i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = φ v := by
        congr 1
        simp

/-- In every basis, the coordinate sum computes the contraction. The two linear
maps agree on simple tensors, which span. -/
theorem basisContraction_eq (e : Module.Basis ι K V)
    (X : W ⊗[K] (V ⊗[K] Module.Dual K V)) : basisContraction e X = contraction X := by
  have agree : (basisContraction e : W ⊗[K] (V ⊗[K] Module.Dual K V) →ₗ[K] W) =
      contraction := by
    ext w v φ
    change basisContraction e (w ⊗ₜ[K] (v ⊗ₜ[K] φ)) = contraction (w ⊗ₜ[K] (v ⊗ₜ[K] φ))
    rw [basisContraction_simple, contraction_simple, dual_basis_sum]
  exact LinearMap.congr_fun agree X

/-- **Contraction does not depend on the basis.** The sum in any basis is the
contraction, so the sums in two bases agree. -/
theorem contraction_basis_independent (e : Module.Basis ι K V) (f : Module.Basis κ K V)
    (X : W ⊗[K] (V ⊗[K] Module.Dual K V)) :
    basisContraction e X = contraction X ∧ basisContraction e X = basisContraction f X :=
  ⟨basisContraction_eq e X, (basisContraction_eq e X).trans (basisContraction_eq f X).symm⟩

/-- The dual basis in dimension two. For `v = 2e₁ + e₂` and `φ = 3e¹ - e²`, evaluation
gives `5` in `K`. The coordinates of `v` are `2, 1` and those of `φ` are `3, -1`, so the
coordinate sum is `2 · 3 + 1 · (-1) = 5`. -/
theorem dual_basis_example (e : Module.Basis (Fin 2) K V) :
    (∀ i j, e.dualBasis i (e j) = if i = j then 1 else 0) ∧
      ((3 : K) • e.dualBasis 0 - e.dualBasis 1) ((2 : K) • e 0 + e 1) = 5 ∧
      ∑ i, e.dualBasis i ((2 : K) • e 0 + e 1) *
        ((3 : K) • e.dualBasis 0 - e.dualBasis 1) (e i) = 5 := by
  have dual : ∀ i j, e.dualBasis i (e j) = if i = j then 1 else 0 := by
    intro i j
    simp [Finsupp.single_apply, eq_comm]
  have value : ((3 : K) • e.dualBasis 0 - e.dualBasis 1) ((2 : K) • e 0 + e 1) = 5 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul, dual, smul_eq_mul]
    norm_num
  have v₀ : e.dualBasis 0 ((2 : K) • e 0 + e 1) = 2 := by
    simp only [map_add, map_smul, dual, smul_eq_mul]
    norm_num
  have v₁ : e.dualBasis 1 ((2 : K) • e 0 + e 1) = 1 := by
    simp only [map_add, map_smul, dual, smul_eq_mul]
    norm_num
  have φ₀ : ((3 : K) • e.dualBasis 0 - e.dualBasis 1) (e 0) = 3 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, dual, smul_eq_mul]
    norm_num
  have φ₁ : ((3 : K) • e.dualBasis 0 - e.dualBasis 1) (e 1) = -1 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, dual, smul_eq_mul]
    norm_num
  refine ⟨dual, value, ?_⟩
  rw [Fin.sum_univ_two, v₀, v₁, φ₀, φ₁]
  norm_num

end Contraction

end ATG.Tensor.LocalMaps
