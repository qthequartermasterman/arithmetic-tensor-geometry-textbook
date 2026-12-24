import ATG.Tensor.LocalMaps
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic.NoncommRing

/-!
# Strassen's seven products

The optional section of chapter 2. The entries `a, …, h` of the two matrices are
`A 0 0, …, B 1 1`, and the products `p₁, …, p₇` have the indices 0 to 6.

1. `strassen_formula` expands the four combinations of the seven products. It exchanges no
   factors, so it holds over every ring.
2. `matrixMultiplication` is the tensor `μ` in `M* ⊗ M* ⊗ M`, and `evaluate A B` evaluates the
   two dual factors on `A` and `B`.
3. Two tensors with the same values on all matrix units are equal. So the sum of the seven
   simple tensors is `μ`, and local maps send `Δ₃(7)` to it.
-/

open scoped BigOperators TensorProduct

namespace ATG.Tensor.LocalMaps

/-! ## The seven products -/

section Products

variable {R : Type*} [Ring R]

/-- The seven products. The factor from `A` always stands on the left. -/
def strassenProducts (A B : Matrix (Fin 2) (Fin 2) R) : Fin 7 → R :=
  ![(A 0 0 + A 1 1) * (B 0 0 + B 1 1), (A 1 0 + A 1 1) * B 0 0, A 0 0 * (B 0 1 - B 1 1),
    A 1 1 * (B 1 0 - B 0 0), (A 0 0 + A 0 1) * B 1 1, (A 1 0 - A 0 0) * (B 0 0 + B 0 1),
    (A 0 1 - A 1 1) * (B 1 0 + B 1 1)]

/-- The combinations of the products that enter the output. -/
def strassenOutput (p : Fin 7 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![p 0 + p 3 - p 4 + p 6, p 2 + p 4; p 1 + p 3, p 0 - p 1 + p 2 + p 5]

/-- The four expansions. They use only the distributive laws. -/
theorem strassen_formula (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenOutput (strassenProducts A B) = A * B := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [strassenOutput, strassenProducts] <;> noncomm_ring

variable (K : Type*) [CommRing K] [Algebra K R]

variable (R) in
/-- The linear forms `α_r` in the entries of the first matrix. -/
def leftForm : Fin 7 → Matrix (Fin 2) (Fin 2) R →ₗ[K] R :=
  let e := Matrix.entryLinearMap K R (m := Fin 2) (n := Fin 2)
  ![e 0 0 + e 1 1, e 1 0 + e 1 1, e 0 0, e 1 1, e 0 0 + e 0 1, e 1 0 - e 0 0, e 0 1 - e 1 1]

variable (R) in
/-- The linear forms `β_r` in the entries of the second matrix. -/
def rightForm : Fin 7 → Matrix (Fin 2) (Fin 2) R →ₗ[K] R :=
  let e := Matrix.entryLinearMap K R (m := Fin 2) (n := Fin 2)
  ![e 0 0 + e 1 1, e 0 0, e 0 1 - e 1 1, e 1 0 - e 0 0, e 1 1, e 0 0 + e 0 1, e 1 0 + e 1 1]

/-- The matrices `C_r` of the coefficients with which `p_r` enters the output. -/
def outputMatrix : Fin 7 → Matrix (Fin 2) (Fin 2) K :=
  ![!![1, 0; 0, 1], !![0, 0; 1, -1], !![0, 1; 0, 1], !![1, 0; 1, 0], !![-1, 1; 0, 0],
    !![0, 0; 0, 1], !![1, 0; 0, 0]]

/-- Each product is `p_r = α_r(A) β_r(B)`. -/
theorem strassenProducts_eq (A B : Matrix (Fin 2) (Fin 2) R) (r : Fin 7) :
    strassenProducts A B r = leftForm R K r A * rightForm R K r B := by
  fin_cases r <;> rfl

theorem strassenOutput_eq_sum (p : Fin 7 → R) (i k : Fin 2) :
    strassenOutput p i k = ∑ r, outputMatrix K r i k • p r := by
  simp only [Fin.sum_univ_seven]
  fin_cases i <;> fin_cases k <;> simp [strassenOutput, outputMatrix, sub_eq_add_neg]

/-- The product of two matrices as a sum over the seven products. -/
theorem mul_eq_sum_products (A B : Matrix (Fin 2) (Fin 2) R) (i k : Fin 2) :
    (A * B) i k = ∑ r, outputMatrix K r i k • (leftForm R K r A * rightForm R K r B) := by
  rw [← strassen_formula, strassenOutput_eq_sum K]
  simp only [strassenProducts_eq K]

end Products

/-! ## The matrix multiplication tensor -/

section Tensor

variable (K : Type*) [Field K] (n : ℕ)

/-- The factors `M*`, `M*` and `M`, where `M` is the space of `n × n` matrices. -/
def Factor : Fin 3 → Type _
  | 0 => Module.Dual K (Matrix (Fin n) (Fin n) K)
  | 1 => Module.Dual K (Matrix (Fin n) (Fin n) K)
  | 2 => Matrix (Fin n) (Fin n) K

instance : ∀ s, AddCommGroup (Factor K n s)
  | 0 => inferInstanceAs (AddCommGroup (Module.Dual K (Matrix (Fin n) (Fin n) K)))
  | 1 => inferInstanceAs (AddCommGroup (Module.Dual K (Matrix (Fin n) (Fin n) K)))
  | 2 => inferInstanceAs (AddCommGroup (Matrix (Fin n) (Fin n) K))

instance : ∀ s, Module K (Factor K n s)
  | 0 => inferInstanceAs (Module K (Module.Dual K (Matrix (Fin n) (Fin n) K)))
  | 1 => inferInstanceAs (Module K (Module.Dual K (Matrix (Fin n) (Fin n) K)))
  | 2 => inferInstanceAs (Module K (Matrix (Fin n) (Fin n) K))

variable {K n}

/-- Two functionals and a matrix, as one element of each factor. -/
def simpleFactors (α β : Module.Dual K (Matrix (Fin n) (Fin n) K)) (C : Matrix (Fin n) (Fin n) K) :
    ∀ s, Factor K n s
  | 0 => α
  | 1 => β
  | 2 => C

variable (K n) in
/-- The matrix multiplication tensor `μ = Σ E^{ij} ⊗ E^{jk} ⊗ E_{ik}`. The coordinate functional
`E^{ij}` reads the entry `(i, j)`. -/
noncomputable def matrixMultiplication : ⨂[K] s, Factor K n s :=
  ∑ i, ∑ j, ∑ k, PiTensorProduct.tprod K
    (simpleFactors (Matrix.entryLinearMap K K i j) (Matrix.entryLinearMap K K j k)
      (Matrix.single i k 1))

/-- Evaluate a functional in the first factor on `A`. -/
def readFirst (A : Matrix (Fin n) (Fin n) K) : Factor K n 0 →ₗ[K] K :=
  (LinearMap.applyₗ A : Module.Dual K (Matrix (Fin n) (Fin n) K) →ₗ[K] K)

/-- Evaluate a functional in the second factor on `B`. -/
def readSecond (B : Matrix (Fin n) (Fin n) K) : Factor K n 1 →ₗ[K] K :=
  (LinearMap.applyₗ B : Module.Dual K (Matrix (Fin n) (Fin n) K) →ₗ[K] K)

/-- The third factor is a matrix. -/
def readThird : Factor K n 2 →ₗ[K] Matrix (Fin n) (Fin n) K :=
  (LinearMap.id : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)

/-- Evaluate the two dual factors on `A` and `B`. -/
noncomputable def evaluate (A B : Matrix (Fin n) (Fin n) K) :
    (⨂[K] s, Factor K n s) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  PiTensorProduct.lift
    { toFun := fun x => (readFirst A (x 0) * readSecond B (x 1)) • readThird (x 2)
      map_update_add' := by
        intro inst x s y z
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
        fin_cases s <;> simp [add_mul, mul_add, add_smul]
      map_update_smul' := by
        intro inst x s c y
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
        fin_cases s <;> simp [mul_smul, mul_left_comm, smul_comm c] }

theorem evaluate_tprod (A B : Matrix (Fin n) (Fin n) K) (x : ∀ s, Factor K n s) :
    evaluate A B (PiTensorProduct.tprod K x) =
      (readFirst A (x 0) * readSecond B (x 1)) • readThird (x 2) :=
  PiTensorProduct.lift.tprod _

theorem evaluate_simple (A B : Matrix (Fin n) (Fin n) K)
    (α β : Module.Dual K (Matrix (Fin n) (Fin n) K)) (C : Matrix (Fin n) (Fin n) K) :
    evaluate A B (PiTensorProduct.tprod K (simpleFactors α β C)) = (α A * β B) • C :=
  evaluate_tprod A B _

/-- Evaluating the two dual factors of `μ` on `A` and `B` gives `AB`. -/
theorem evaluate_matrixMultiplication (A B : Matrix (Fin n) (Fin n) K) :
    evaluate A B (matrixMultiplication K n) = A * B := by
  simp only [matrixMultiplication, map_sum, evaluate_simple]
  ext a c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.entryLinearMap_apply,
    Matrix.mul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
  simp

variable (K n) in
/-- The bases `E^{ij}`, `E^{jk}` and `E_{ik}` of the three factors. -/
noncomputable def factorBasis : ∀ s, Module.Basis (Fin n × Fin n) K (Factor K n s)
  | 0 => (Matrix.stdBasis K (Fin n) (Fin n)).dualBasis
  | 1 => (Matrix.stdBasis K (Fin n) (Fin n)).dualBasis
  | 2 => Matrix.stdBasis K (Fin n) (Fin n)

/-- The coefficients of a tensor are the entries of its values on pairs of matrix units. -/
theorem coefficient_eq_evaluate (T : ⨂[K] s, Factor K n s) (l : Fin 3 → Fin n × Fin n) :
    (Basis.piTensorProduct (factorBasis K n)).repr T l =
      evaluate (Matrix.single (l 0).1 (l 0).2 1) (Matrix.single (l 1).1 (l 1).2 1) T
        (l 2).1 (l 2).2 := by
  let read : (⨂[K] s, Factor K n s) →ₗ[K] K := (Finsupp.lapply l) ∘ₗ
    (Basis.piTensorProduct (factorBasis K n)).repr.toLinearMap
  let value : (⨂[K] s, Factor K n s) →ₗ[K] K :=
    Matrix.entryLinearMap K K (l 2).1 (l 2).2 ∘ₗ
      evaluate (Matrix.single (l 0).1 (l 0).2 1) (Matrix.single (l 1).1 (l 1).2 1)
  have agree : read = value := by
    apply PiTensorProduct.ext
    ext x
    change (Basis.piTensorProduct (factorBasis K n)).repr (PiTensorProduct.tprod K x) l =
      evaluate _ _ (PiTensorProduct.tprod K x) (l 2).1 (l 2).2
    rw [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_three, evaluate_tprod,
      Matrix.smul_apply, smul_eq_mul]
    have dual : ∀ (α : Module.Dual K (Matrix (Fin n) (Fin n) K)) (p : Fin n × Fin n),
        (Matrix.stdBasis K (Fin n) (Fin n)).dualBasis.repr α p = α (Matrix.single p.1 p.2 1) :=
      fun α p => by rw [Module.Basis.dualBasis_repr, Matrix.stdBasis_eq_single]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (dual _ _) (dual _ _)) rfl
  exact LinearMap.congr_fun agree T

/-- Two tensors with the same values on all pairs of matrices are equal. It is enough to use
matrix units. -/
theorem ext_evaluate {T T' : ⨂[K] s, Factor K n s} (h : ∀ A B, evaluate A B T = evaluate A B T') :
    T = T' :=
  (Basis.piTensorProduct (factorBasis K n)).repr.injective <| Finsupp.ext fun l => by
    rw [coefficient_eq_evaluate, coefficient_eq_evaluate, h]

/-- The local maps that send `z_r` to `α_r`, `β_r` and `C_r`. -/
noncomputable def tableMaps {q : ℕ} (α β : Fin q → Module.Dual K (Matrix (Fin n) (Fin n) K))
    (C : Fin q → Matrix (Fin n) (Fin n) K) : ∀ s, (Fin q → K) →ₗ[K] Factor K n s :=
  fun s => (Pi.basisFun K (Fin q)).constr K fun r => simpleFactors (α r) (β r) (C r) s

/-- They send `Δ₃(q)` to the sum of `α_r ⊗ β_r ⊗ C_r`. -/
theorem map_tableMaps {q : ℕ} (α β : Fin q → Module.Dual K (Matrix (Fin n) (Fin n) K))
    (C : Fin q → Matrix (Fin n) (Fin n) K) :
    PiTensorProduct.map (tableMaps α β C) (sharedLabelTensor K q) =
      ∑ r, PiTensorProduct.tprod K (simpleFactors (α r) (β r) (C r)) := by
  rw [shared_label_image_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun s => ?_)
  rw [tableMaps, ← Pi.basisFun_apply, Module.Basis.constr_basis]

variable (K) in
/-- **Strassen's calculation.** The seven products give `AB`, evaluating `μ` gives `AB`, and the
maps `z_r ↦ α_r, β_r, C_r` send `Δ₃(7)` to `μ`. So `μ` is a restriction of `Δ₃(7)`, over every
field. -/
theorem strassen :
    (∀ A B : Matrix (Fin 2) (Fin 2) K, strassenOutput (strassenProducts A B) = A * B) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, evaluate A B (matrixMultiplication K 2) = A * B) ∧
    PiTensorProduct.map (tableMaps (leftForm K K) (rightForm K K) (outputMatrix K))
      (sharedLabelTensor K 7) = matrixMultiplication K 2 ∧
    restriction (matrixMultiplication K 2) (sharedLabelTensor K 7) := by
  have image : PiTensorProduct.map (tableMaps (leftForm K K) (rightForm K K) (outputMatrix K))
      (sharedLabelTensor K 7) = matrixMultiplication K 2 := by
    rw [map_tableMaps]
    refine ext_evaluate fun A B => ?_
    rw [evaluate_matrixMultiplication, map_sum]
    ext i k
    rw [mul_eq_sum_products K, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [evaluate_simple, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  exact ⟨strassen_formula, evaluate_matrixMultiplication, image, _, image.symm⟩

end Tensor

end ATG.Tensor.LocalMaps
