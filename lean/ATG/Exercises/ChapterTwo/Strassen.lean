import ATG.Tensor.LocalMaps.Strassen
import ATG.Tensor.Cuts.GHZW

/-!
# Exercise solutions for chapter 2: seven multiplications

Checked solutions for the exercises of the optional section. The products `p₁, …, p₇` have the
indices 0 to 6, and the entries `a, …, h` are `A 0 0, …, B 1 1`.
-/

open scoped BigOperators TensorProduct

namespace ATG.Exercises.ChapterTwo

open ATG.Tensor.LocalMaps

/-! ## The seven products -/

section Products

/-- Seven: `AB` is a combination of seven products `α_r(A) β_r(B)`, and no factor is zero for all
inputs. -/
theorem exercise15 (K : Type*) [Field K] :
    (∀ (A B : Matrix (Fin 2) (Fin 2) K) (i k : Fin 2),
      (A * B) i k = ∑ r, outputMatrix K r i k • (leftForm K K r A * rightForm K K r B)) ∧
    Fintype.card (Fin 7) = 7 ∧ ∀ r, leftForm K K r ≠ 0 ∧ rightForm K K r ≠ 0 := by
  refine ⟨mul_eq_sum_products K, Fintype.card_fin 7, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have at00 := LinearMap.congr_fun h (Matrix.single 0 0 1)
    have at11 := LinearMap.congr_fun h (Matrix.single 1 1 1)
    fin_cases r <;> simp [leftForm] at at00 at11
  · have at00 := LinearMap.congr_fun h (Matrix.single 0 0 1)
    have at11 := LinearMap.congr_fun h (Matrix.single 1 1 1)
    fin_cases r <;> simp [rightForm] at at00 at11

/-- Each input is evaluated by a linear functional. A term `α ⊗ β ⊗ C` takes `A` and `B` to
`α(A) β(B) C`, with `α` in the dual of the first input space and `β` in the dual of the second.
The sum of these terms in `μ` gives `AB`. -/
theorem exercise16 {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (∀ (α β : Module.Dual K (Matrix (Fin n) (Fin n) K)) (C : Matrix (Fin n) (Fin n) K),
      evaluate A B (PiTensorProduct.tprod K (simpleFactors α β C)) = (α A * β B) • C) ∧
    evaluate A B (matrixMultiplication K n) = A * B :=
  ⟨evaluate_simple A B, evaluate_matrixMultiplication A B⟩

section Ring

variable {R : Type*} [CommRing R]

/-- `p₅ = ah + bh` enters the upper-left entry with coefficient `-1` and the upper-right entry
with coefficient `1`. The other equations show the cancellations: `ah` is in `p₁`, `bh` is in
`p₇`, and `-ah` is in `p₃`. -/
theorem exercise18 (A B : Matrix (Fin 2) (Fin 2) R) :
    outputMatrix R 4 = !![-1, 1; 0, 0] ∧
    strassenProducts A B 4 = A 0 0 * B 1 1 + A 0 1 * B 1 1 ∧
    strassenProducts A B 0 =
      A 0 0 * B 0 0 + A 0 0 * B 1 1 + A 1 1 * B 0 0 + A 1 1 * B 1 1 ∧
    strassenProducts A B 6 =
      A 0 1 * B 1 0 + A 0 1 * B 1 1 - A 1 1 * B 1 0 - A 1 1 * B 1 1 ∧
    strassenProducts A B 2 = A 0 0 * B 0 1 - A 0 0 * B 1 1 ∧
    strassenProducts A B 2 + strassenProducts A B 4 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [strassenProducts] <;> ring

/-- If `A = 0`, every first factor is zero, so all seven products are zero. -/
theorem exercise19 (B : Matrix (Fin 2) (Fin 2) R) (r : Fin 7) : strassenProducts 0 B r = 0 := by
  fin_cases r <;> simp [strassenProducts]

end Ring

/-- The seven products for `A = (1 2; 3 4)` and `B = (5 6; 7 8)`, the output, and the direct
product. -/
theorem strassen_numbers :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 4]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![5, 6; 7, 8]
    strassenProducts A B = ![65, 35, -2, 8, 24, 22, -30] ∧
      strassenOutput (strassenProducts A B) = !![19, 22; 43, 50] ∧
      A * B = !![19, 22; 43, 50] := by
  intro A B
  have products : strassenProducts A B = ![65, 35, -2, 8, 24, 22, -30] := by
    funext r
    fin_cases r <;> norm_num [strassenProducts, A, B]
  have output : strassenOutput (strassenProducts A B) = !![19, 22; 43, 50] := by
    rw [products]
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [strassenOutput]
  refine ⟨products, output, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]

end Products

/-! ## Which fields -/

section Fields

/-- A formula with coefficients in `R` finds every product `AB` exactly when its coefficients on
the matrix units are those of `μ`. -/
theorem formula_iff_coefficients {R : Type*} [CommRing R] {q : ℕ}
    (α β C : Fin q → Fin 2 → Fin 2 → R) (c : R) :
    (∀ (A B : Matrix (Fin 2) (Fin 2) R) (i k : Fin 2), c * (A * B) i k =
      ∑ r, (∑ a, ∑ b, α r a b * A a b) * (∑ a, ∑ b, β r a b * B a b) * C r i k) ↔
    ∀ a b d e i k, ∑ r, α r a b * β r d e * C r i k =
      if a = i ∧ b = d ∧ e = k then c else 0 := by
  constructor
  · intro h a b d e i k
    have read : ∀ (γ : Fin 2 → Fin 2 → R) (a b : Fin 2),
        ∑ a', ∑ b', γ a' b' * Matrix.single a b (1 : R) a' b' = γ a b := by
      intro γ a b
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
    have unit := h (Matrix.single a b 1) (Matrix.single d e 1) i k
    simp only [read] at unit
    rw [← unit, Matrix.mul_apply]
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> fin_cases i <;> fin_cases k <;>
      simp [Fin.sum_univ_two]
  · intro h A B i k
    have expand : ∑ r, (∑ a, ∑ b, α r a b * A a b) * (∑ d, ∑ e, β r d e * B d e) * C r i k =
        ∑ a, ∑ b, ∑ d, ∑ e, A a b * B d e * ∑ r, α r a b * β r d e * C r i k := by
      simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [expand, Matrix.mul_apply]
    simp only [h]
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> ring

/-- The step that sends coefficients to their images in the field needs an image of `1/2`. There
is one exactly when `2 ≠ 0`. In that case a formula over `ℚ` whose `α_r` and `β_r` have integer
coefficients, and whose `C_r` have entries in `(1/2)ℤ`, also holds over `K`. -/
theorem exercise17 {K : Type*} [Field K] :
    ((∃ x : K, 2 * x = 1) ↔ (2 : K) ≠ 0) ∧
    ((2 : K) ≠ 0 → ∀ α β C : Fin 7 → Fin 2 → Fin 2 → ℤ,
      (∀ (A B : Matrix (Fin 2) (Fin 2) ℚ) (i k : Fin 2), (A * B) i k =
        ∑ r, (∑ a, ∑ b, (α r a b : ℚ) * A a b) * (∑ a, ∑ b, (β r a b : ℚ) * B a b) *
          (C r i k * (2 : ℚ)⁻¹)) →
      ∀ (A B : Matrix (Fin 2) (Fin 2) K) (i k : Fin 2), (A * B) i k =
        ∑ r, (∑ a, ∑ b, (α r a b : K) * A a b) * (∑ a, ∑ b, (β r a b : K) * B a b) *
          (C r i k * (2 : K)⁻¹)) := by
  refine ⟨⟨fun ⟨x, hx⟩ zero => ?_, fun two => ⟨2⁻¹, mul_inv_cancel₀ two⟩⟩, ?_⟩
  · rw [zero, zero_mul] at hx
    exact zero_ne_one hx
  · intro two α β C rational
    -- Without the denominator, the coefficients satisfy equations between integers.
    have doubled : ∀ (A B : Matrix (Fin 2) (Fin 2) ℚ) (i k : Fin 2), 2 * (A * B) i k =
        ∑ r, (∑ a, ∑ b, (α r a b : ℚ) * A a b) * (∑ a, ∑ b, (β r a b : ℚ) * B a b) *
          (C r i k : ℚ) := by
      intro A B i k
      rw [rational, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have integers : ∀ a b d e i k, ∑ r, α r a b * β r d e * C r i k =
        if a = i ∧ b = d ∧ e = k then 2 else 0 := fun a b d e i k => by
      have := (formula_iff_coefficients (fun r a b => (α r a b : ℚ)) (fun r a b => (β r a b : ℚ))
        (fun r i k => (C r i k : ℚ)) 2).mp doubled a b d e i k
      exact_mod_cast this
    -- These equations have images in `K`, where we divide by `2` again.
    have images := (formula_iff_coefficients (fun r a b => (α r a b : K))
      (fun r a b => (β r a b : K)) (fun r i k => (C r i k : K)) 2).mpr fun a b d e i k => by
        have := congrArg (Int.cast : ℤ → K) (integers a b d e i k)
        push_cast at this
        exact this
    intro A B i k
    apply mul_left_cancel₀ two
    rw [images, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp

end Fields

/-! ## A wrong sign -/

section Sign

/-- The seven products of the program, with `(b + d)(g + h)` in place of `p₇`. -/
def wrongProducts {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) : Fin 7 → R :=
  Function.update (strassenProducts A B) 6 ((A 0 1 + A 1 1) * (B 1 0 + B 1 1))

/-- Only the upper-left entry can be wrong. It is too large by `2d(g + h)`. -/
theorem strassen_sign_difference {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenOutput (wrongProducts A B) =
      A * B + !![2 * A 1 1 * (B 1 0 + B 1 1), 0; 0, 0] := by
  rw [← strassen_formula]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [strassenOutput, wrongProducts, strassenProducts]
  ring

/-- The matrix units `A = E₂₂` and `B = E₂₁`, over any commutative ring. -/
theorem wrong_on_units (R : Type*) [CommRing R] :
    (Matrix.single 1 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) R) = Matrix.single 1 0 1 ∧
    strassenOutput (wrongProducts (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) R)
      (Matrix.single 1 0 1)) 0 0 = 2 := by
  have product : (Matrix.single 1 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) R) =
      Matrix.single 1 0 1 := by simp
  refine ⟨product, ?_⟩
  rw [strassen_sign_difference, Matrix.add_apply, product]
  simp

/-- For `A = E₂₂` and `B = E₂₁` the upper-left entry of `AB = E₂₁` is `0`, but over `ℚ` the
program returns `2`. -/
theorem strassen_sign_example :
    (Matrix.single 1 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 1 0 1 ∧
    (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 ∧
    strassenOutput (wrongProducts (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ)
      (Matrix.single 1 0 1)) 0 0 = 2 :=
  ⟨(wrong_on_units ℚ).1, by simp, (wrong_on_units ℚ).2⟩

/-- The program is right for all inputs exactly over fields of characteristic two. The example
shows that `2 = 0` is necessary. -/
theorem strassen_sign_fields (K : Type*) [Field K] :
    (∀ A B : Matrix (Fin 2) (Fin 2) K, strassenOutput (wrongProducts A B) = A * B) ↔ CharP K 2 := by
  constructor
  · intro right
    obtain ⟨product, output⟩ := wrong_on_units K
    rw [right, product] at output
    exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by simpa using output.symm)
  · intro _ A B
    have two : (2 : K) = 0 := CharTwo.two_eq_zero
    rw [strassen_sign_difference]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [two]

/-- The three parts together. -/
theorem strassen_sign_error :
    (∀ {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      strassenOutput (wrongProducts A B) =
        A * B + !![2 * A 1 1 * (B 1 0 + B 1 1), 0; 0, 0]) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℚ, strassenOutput (wrongProducts A B) ≠ A * B) ∧
    ∀ (K : Type*) [Field K],
      (∀ A B : Matrix (Fin 2) (Fin 2) K, strassenOutput (wrongProducts A B) = A * B) ↔
        CharP K 2 := by
  refine ⟨strassen_sign_difference, ⟨Matrix.single 1 1 1, Matrix.single 1 0 1, fun right => ?_⟩,
    strassen_sign_fields⟩
  obtain ⟨product, zero, output⟩ := strassen_sign_example
  rw [right, product, zero] at output
  norm_num at output

end Sign

/-! ## Upper bounds: the usual method and blocks -/

section Upper

variable {K : Type*} [Field K]

/-- The triple `(i, j, k)` with the number `r`. -/
def tripleOf {n : ℕ} (r : Fin (n ^ 3)) : Fin n × Fin n × Fin n :=
  ((finCongr (by ring : n ^ 3 = n * (n * n))).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm))) r

theorem tripleOf_bijective (n : ℕ) : Function.Bijective (tripleOf (n := n)) :=
  Equiv.bijective _

variable (K) in
/-- **The usual algorithm.** Send `z_{ijk}` to `E^{ij}`, `E^{jk}` and `E_{ik}`. The image of
`Δ₃(n³)` is `μ_n`. The term of `(i, j, k)` computes `a_{ij} b_{jk}` and adds it to the output entry
`(i, k)`. -/
theorem standard_restriction (n : ℕ) :
    PiTensorProduct.map (tableMaps
        (fun r => Matrix.entryLinearMap K K (tripleOf r).1 (tripleOf r).2.1)
        (fun r => Matrix.entryLinearMap K K (tripleOf r).2.1 (tripleOf r).2.2)
        (fun r => Matrix.single (tripleOf r).1 (tripleOf r).2.2 1))
      (sharedLabelTensor K (n ^ 3)) = matrixMultiplication K n ∧
    restriction (matrixMultiplication K n) (sharedLabelTensor K (n ^ 3)) ∧
    ∀ (A B : Matrix (Fin n) (Fin n) K) (i j k : Fin n),
      evaluate A B (PiTensorProduct.tprod K (simpleFactors (Matrix.entryLinearMap K K i j)
        (Matrix.entryLinearMap K K j k) (Matrix.single i k 1))) =
          Matrix.single i k (A i j * B j k) := by
  have image : PiTensorProduct.map (tableMaps
        (fun r => Matrix.entryLinearMap K K (tripleOf r).1 (tripleOf r).2.1)
        (fun r => Matrix.entryLinearMap K K (tripleOf r).2.1 (tripleOf r).2.2)
        (fun r => Matrix.single (tripleOf r).1 (tripleOf r).2.2 1))
      (sharedLabelTensor K (n ^ 3)) = matrixMultiplication K n := by
    rw [map_tableMaps, (tripleOf_bijective n).sum_comp fun p : Fin n × Fin n × Fin n =>
      PiTensorProduct.tprod K (simpleFactors (Matrix.entryLinearMap K K p.1 p.2.1)
        (Matrix.entryLinearMap K K p.2.1 p.2.2) (Matrix.single p.1 p.2.2 1))]
    simp only [Fintype.sum_prod_type, matrixMultiplication]
  refine ⟨image, ⟨_, image.symm⟩, fun A B i j k => ?_⟩
  rw [evaluate_simple, Matrix.smul_single]
  simp

/-- A `4 × 4` matrix as a `2 × 2` matrix of blocks. -/
def blocks : Matrix (Fin 4) (Fin 4) K →ₗ[K] Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) K) where
  toFun X i j := Matrix.of fun k l => X (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Block multiplication follows the `2 × 2` formula, with entries in the ring of `2 × 2`
matrices. -/
theorem blocks_mul (X Y : Matrix (Fin 4) (Fin 4) K) : blocks (X * Y) = blocks X * blocks Y := by
  ext i j k l
  rw [Matrix.mul_apply, Matrix.sum_apply]
  change (X * Y) (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = _
  rw [Matrix.mul_apply]
  refine ((finProdFinEquiv (m := 2) (n := 2)).sum_comp fun t : Fin 4 =>
    X (finProdFinEquiv (i, k)) t * Y t (finProdFinEquiv (j, l))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply]; rfl

/-- **Blocks.** The expansions hold in every ring. Apply the formula to the blocks of two `4 × 4`
matrices, and apply it again over `K` to each of the seven products of blocks. This uses `7 · 7`
products of linear forms. -/
theorem strassen_blocks :
    (∀ {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R),
      strassenOutput (strassenProducts A B) = A * B) ∧
    ∃ (α β : Fin 49 → Module.Dual K (Matrix (Fin 4) (Fin 4) K))
      (C : Fin 49 → Matrix (Fin 4) (Fin 4) K),
      ∀ X Y : Matrix (Fin 4) (Fin 4) K, X * Y = ∑ r, (α r X * β r Y) • C r := by
  refine ⟨strassen_formula, ?_⟩
  -- The pair `(r, s)` stands for the product `s` inside the product `r` of blocks.
  let e : Fin 49 ≃ Fin 7 × Fin 7 := (finProdFinEquiv (m := 7) (n := 7)).symm
  let u : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  refine ⟨fun r => leftForm K K (e r).2 ∘ₗ leftForm (Matrix (Fin 2) (Fin 2) K) K (e r).1 ∘ₗ blocks,
    fun r => rightForm K K (e r).2 ∘ₗ rightForm (Matrix (Fin 2) (Fin 2) K) K (e r).1 ∘ₗ blocks,
    fun r => Matrix.of fun x y => outputMatrix K (e r).1 (u x).1 (u y).1 *
      outputMatrix K (e r).2 (u x).2 (u y).2, fun X Y => ?_⟩
  ext x y
  have entry : (X * Y) x y = blocks (X * Y) (u x).1 (u y).1 (u x).2 (u y).2 := by
    change _ = (X * Y) (finProdFinEquiv (u x)) (finProdFinEquiv (u y))
    simp [u]
  rw [entry, blocks_mul, mul_eq_sum_products K, Matrix.sum_apply, Matrix.sum_apply,
    e.sum_comp fun p : Fin 7 × Fin 7 => ((((leftForm K K p.2 ∘ₗ
      leftForm (Matrix (Fin 2) (Fin 2) K) K p.1 ∘ₗ blocks) X) * ((rightForm K K p.2 ∘ₗ
      rightForm (Matrix (Fin 2) (Fin 2) K) K p.1 ∘ₗ blocks) Y)) • (Matrix.of fun x y =>
        outputMatrix K p.1 (u x).1 (u y).1 * outputMatrix K p.2 (u x).2 (u y).2 :
          Matrix (Fin 4) (Fin 4) K)) x y, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_apply, mul_eq_sum_products K, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.smul_apply, Matrix.of_apply, LinearMap.comp_apply, smul_eq_mul]
  ring

end Upper

/-! ## A lower bound -/

section Lower

open ATG.Tensor.Cuts

variable (K : Type*) [Field K]

/-- The flattening of `μ` at the first site has rank at least `4`. The row of `E^{ij}` has a `1` in
the column `(E^{j1}, E_{i1})`, and the other rows have a `0` there. -/
theorem four_le_cutRank :
    4 ≤ cutRank {0} (coefficients (factorBasis K 2) (matrixMultiplication K 2)) := by
  let row : Fin 2 × Fin 2 → ∀ v : {v : Fin 3 // v ∈ ({0} : Finset (Fin 3))}, Fin 2 × Fin 2 :=
    fun p _ => p
  let column : Fin 2 × Fin 2 → ∀ v : {v : Fin 3 // v ∉ ({0} : Finset (Fin 3))}, Fin 2 × Fin 2 :=
    fun p v => if v.1 = 1 then (p.2, 0) else (p.1, 0)
  have identity : (flattening {0} (coefficients (factorBasis K 2)
      (matrixMultiplication K 2))).submatrix row column = 1 := by
    ext p p'
    have join : joinLabels (O := fun _ : Fin 3 => Fin 2 × Fin 2) {0} (row p) (column p') =
        ![p, (p'.2, 0), (p'.1, 0)] := by
      funext v
      fin_cases v
      · exact joinLabels_mem (O := fun _ : Fin 3 => Fin 2 × Fin 2) {0} (row p) (column p')
          ⟨0, by decide⟩
      · exact joinLabels_notMem (O := fun _ : Fin 3 => Fin 2 × Fin 2) {0} (row p) (column p')
          ⟨1, by decide⟩
      · exact joinLabels_notMem (O := fun _ : Fin 3 => Fin 2 × Fin 2) {0} (row p) (column p')
          ⟨2, by decide⟩
    change (Basis.piTensorProduct (factorBasis K 2)).repr (matrixMultiplication K 2)
      (joinLabels (O := fun _ : Fin 3 => Fin 2 × Fin 2) {0} (row p) (column p')) = _
    rw [join, coefficient_eq_evaluate, evaluate_matrixMultiplication]
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := p'
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have bound := Matrix.rank_submatrix_le (flattening {0} (coefficients (factorBasis K 2)
    (matrixMultiplication K 2))) row column
  rwa [identity, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin] at bound

/-- If `μ` is a restriction of `Δ₃(q)`, it is a sum of `q` simple tensors, so `q ≥ 4`. -/
theorem four_le_of_restriction {q : ℕ}
    (h : restriction (matrixMultiplication K 2) (sharedLabelTensor K q)) : 4 ≤ q := by
  obtain ⟨A, image⟩ := h
  have sum : IsSumOfSimple (matrixMultiplication K 2) q :=
    image ▸ IsSumOfSimple.map ⟨fun l _ => Pi.single l 1, rfl⟩ A
  exact (four_le_cutRank K).trans (sum.cutRank_le _ _)

/-- `μ` is not a restriction of `Δ₃(3)`. So at least four products are needed. Together with
Strassen's calculation, the smallest number is one of 4, 5, 6 and 7. -/
theorem matrix_multiplication_not_three :
    ¬restriction (matrixMultiplication K 2) (sharedLabelTensor K 3) ∧
    ∃ q, IsLeast {q | restriction (matrixMultiplication K 2) (sharedLabelTensor K q)} q ∧
      4 ≤ q ∧ q ≤ 7 := by
  refine ⟨fun h => absurd (four_le_of_restriction K h) (by norm_num), ?_⟩
  have seven := (strassen K).2.2.2
  classical
  let least := Nat.find (p := fun q => restriction (matrixMultiplication K 2)
    (sharedLabelTensor K q)) ⟨7, seven⟩
  have works : restriction (matrixMultiplication K 2) (sharedLabelTensor K least) :=
    Nat.find_spec (p := fun q => restriction (matrixMultiplication K 2)
      (sharedLabelTensor K q)) ⟨7, seven⟩
  exact ⟨least, ⟨works, fun q hq => Nat.find_min' _ hq⟩, four_le_of_restriction K works,
    Nat.find_min' _ seven⟩

/-- No. The calculation shows that seven products are enough, which is only an upper bound. An
upper bound need not be the smallest possible number: with a product that is not used, the same
calculation also shows that eight products are enough. -/
theorem exercise20 :
    restriction (matrixMultiplication K 2) (sharedLabelTensor K 7) ∧
    restriction (matrixMultiplication K 2) (sharedLabelTensor K 8) ∧
    ¬IsLeast {q | restriction (matrixMultiplication K 2) (sharedLabelTensor K q)} 8 := by
  have seven := (strassen K).2.2.2
  refine ⟨seven, ?_, fun least => absurd (least.2 seven) (by norm_num)⟩
  refine ⟨tableMaps (Fin.snoc (leftForm K K) 0) (Fin.snoc (rightForm K K) 0)
    (Fin.snoc (outputMatrix K) 0), ?_⟩
  rw [map_tableMaps, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← map_tableMaps, (strassen K).2.2.1]
  refine (add_eq_left.mpr (ext_evaluate fun A B => ?_)).symm
  rw [evaluate_simple, map_zero, smul_zero]

end Lower

end ATG.Exercises.ChapterTwo
