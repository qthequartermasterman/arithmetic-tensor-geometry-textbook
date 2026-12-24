import ATG.Exercises.ChapterThree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exercise solutions for chapter 3: constructions and costs

Networks on connected graphs and trees, a network that attains every cut bound, and the cost
bounds for cycles and complete graphs. In every graph each wire has two ends, so the singleton
cuts multiply to the square of the product of all dimensions. This gives both cost bounds.
-/

open scoped BigOperators

namespace ATG.Exercises.ChapterThree

open ATG.Tensor.Cuts

/-! ## Connected graphs and trees -/

section Connected

variable {V E : Type*} (G : Multigraph V E)

/-- Two sites are linked by the wires in `A` if some route along these wires joins them. -/
def Linked (A : Set E) : V → V → Prop :=
  Relation.EqvGen fun u v => ∃ e ∈ A, G.tail e = u ∧ G.head e = v

/-- Every two sites are joined by a route. -/
def IsConnected : Prop := ∀ u v, Linked G Set.univ u v

/-- A cycle consists of a wire and a route between its ends that avoids it. -/
def HasNoCycle : Prop := ∀ e, ¬Linked G {e}ᶜ (G.tail e) (G.head e)

variable {G}

/-- A function that agrees at the two ends of every wire in `A` is constant along routes. -/
theorem Linked.eq {A : Set E} {α : Type*} {f : V → α} (h : ∀ e ∈ A, f (G.tail e) = f (G.head e))
    {u v : V} (link : Linked G A u v) : f u = f v := by
  induction link with
  | rel _ _ step => obtain ⟨e, he, rfl, rfl⟩ := step; exact h e he
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every array entry is `1` if the output label and the values on all wires at the site are
equal, and `0` otherwise. -/
def equalArrays (G : Multigraph V E) (K : Type*) [Field K] (q : ℕ) :
    Arrays G K (fun _ => Fin q) (fun _ => Fin q) :=
  fun _ i s => if ∀ e, s e = i then 1 else 0

/-- **A network on every connected graph.** Connectedness forces all wire values and all labels
to be equal, and for equal labels exactly one choice of values contributes. -/
theorem connected_build (connected : IsConnected G) (K : Type*) [Field K] (q : ℕ) :
    network G (equalArrays G K q) = sharedLabel V K q := by
  funext i
  have term : ∀ x : E → Fin q, ∏ v, equalArrays G K q v (i v) (fun e => x e) =
      if ∀ v, ∀ e : {e // G.Meets v e}, x e = i v then 1 else 0 := fun x => Fintype.prod_boole
  have only : ∀ x : E → Fin q, x ≠ (fun e => i (G.tail e)) →
      ¬∀ v, ∀ e : {e // G.Meets v e}, x e = i v := fun x hx h =>
    hx (funext fun e => h (G.tail e) ⟨e, Or.inl rfl⟩)
  have agree : (∀ v, ∀ e : {e // G.Meets v e}, i (G.tail e) = i v) ↔ ∀ v u, i v = i u := by
    refine ⟨fun h v u => ?_, fun h v e => h _ _⟩
    exact (connected v u).eq fun e _ => h (G.head e) ⟨e, Or.inr rfl⟩
  rw [network]
  simp only [term]
  rw [Fintype.sum_eq_single (fun e => i (G.tail e)) fun x hx => ite_eq_right (only x hx)]
  exact if_congr agree rfl rfl

omit [DecidableEq V] [Fintype E] in
/-- Removing a wire of a tree leaves two pieces, and only this wire crosses between them. -/
theorem exists_cut_of_hasNoCycle (acyclic : HasNoCycle G) (e : E) :
    ∃ S : Finset V, S.Nonempty ∧ (∃ v, v ∉ S) ∧ ∀ f, G.Crosses S f ↔ f = e := by
  classical
  let S : Finset V := Finset.univ.filter (Linked G {e}ᶜ (G.tail e))
  have mem : ∀ v, v ∈ S ↔ Linked G {e}ᶜ (G.tail e) v := fun v => by simp [S]
  have tail_mem : G.tail e ∈ S := (mem _).mpr (.refl _)
  have head_notMem : G.head e ∉ S := fun h => acyclic e ((mem _).mp h)
  refine ⟨S, ⟨_, tail_mem⟩, ⟨_, head_notMem⟩, fun f => ⟨fun crosses => ?_, ?_⟩⟩
  · by_contra different
    have step : Linked G {e}ᶜ (G.tail f) (G.head f) := .rel _ _ ⟨f, different, rfl, rfl⟩
    refine crosses ?_
    rw [mem, mem]
    exact ⟨fun h => h.trans _ _ _ step, fun h => h.trans _ _ _ (step.symm _ _)⟩
  · rintro rfl same
    exact head_notMem (same.mp tail_mem)

/-- The simple graph with the same sites, in which joined sites are adjacent. -/
def simpleGraph (G : Multigraph V E) : SimpleGraph V where
  Adj u v := ∃ e, s(G.tail e, G.head e) = s(u, v)
  symm := ⟨fun u v ⟨e, h⟩ => ⟨e, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, h⟩ => G.no_loops e (by
    rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact h.trans h'.symm)⟩

/-- A connected graph with no cycle has one wire fewer than it has sites. The count is
Mathlib's theorem on trees. -/
theorem card_wires_of_tree [Nonempty V] (connected : IsConnected G) (acyclic : HasNoCycle G) :
    Fintype.card E + 1 = Fintype.card V := by
  classical
  have link_of_eq : ∀ {A : Set E} {e : E} {u v : V}, e ∈ A →
      s(G.tail e, G.head e) = s(u, v) → Linked G A u v := by
    intro A e u v he h
    have step : Linked G A (G.tail e) (G.head e) := .rel _ _ ⟨e, he, rfl, rfl⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact step
    · exact step.symm _ _
  have tree : (simpleGraph G).IsTree := by
    refine ⟨⟨fun u v => ?_⟩, ?_⟩
    · have link := connected u v
      induction link with
      | rel _ _ step =>
        obtain ⟨e, -, rfl, rfl⟩ := step
        exact SimpleGraph.Adj.reachable ⟨e, rfl⟩
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
      rintro u v ⟨e, h⟩
      rw [SimpleGraph.isBridge_iff]
      rintro ⟨walk⟩
      have along : ∀ {a b : V}, ((simpleGraph G).deleteEdges {s(u, v)}).Walk a b →
          Linked G {e}ᶜ a b := by
        intro a b route
        induction route with
        | nil => exact .refl _
        | cons step _ ih =>
          obtain ⟨⟨f, hf⟩, avoids⟩ := SimpleGraph.deleteEdges_adj.mp step
          refine (link_of_eq (e := f) ?_ hf).trans _ _ _ ih
          rintro rfl
          exact avoids (hf.symm.trans h)
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact acyclic e (along walk)
      · exact acyclic e ((along walk).symm _ _)
  have injective : Function.Injective fun e => s(G.tail e, G.head e) := by
    intro e f h
    by_contra different
    exact acyclic e (link_of_eq (A := {e}ᶜ) (e := f) (fun h => different h.symm) h.symm)
  have image : (simpleGraph G).edgeFinset = Finset.univ.image fun e => s(G.tail e, G.head e) := by
    ext edge
    induction edge using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp [simpleGraph]
  rw [← tree.card_edgeFinset, image, Finset.card_image_of_injective _ injective, Finset.card_univ]

/-- The cost of wires of length one: the sum of the logarithms of their dimensions. -/
noncomputable def unitCost (d : E → ℕ) : ℝ := ∑ e, Real.logb 2 (d e)

/-- **Trees.** Every wire needs dimension at least `q`, and the least cost is
`(n - 1) log₂ q`. -/
theorem tree_minimum [Nonempty V] (connected : IsConnected G) (acyclic : HasNoCycle G)
    (K : Type*) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    (∀ (d : E → ℕ) (t : Arrays G K (fun _ => Fin q) (fun e => Fin (d e))),
      network G t = sharedLabel V K q → ∀ e, q ≤ d e) ∧
    IsLeast {c | ∃ (d : E → ℕ) (t : Arrays G K (fun _ => Fin q) (fun e => Fin (d e))),
      network G t = sharedLabel V K q ∧ c = unitCost d}
      ((Fintype.card V - 1 : ℝ) * Real.logb 2 q) := by
  have wires : ∀ (d : E → ℕ) (t : Arrays G K (fun _ => Fin q) (fun e => Fin (d e))),
      network G t = sharedLabel V K q → ∀ e, q ≤ d e := by
    intro d t h e
    obtain ⟨S, inside, outside, only⟩ := exists_cut_of_hasNoCycle acyclic e
    have bound := sharedLabel_le_crossing_product t h inside outside
    rwa [crossingProduct, Finset.filter_congr fun f _ => only f, Finset.filter_eq',
      ite_eq_left (Finset.mem_univ e), Finset.prod_singleton, Fintype.card_fin] at bound
  have count : (Fintype.card V - 1 : ℝ) = Fintype.card E := by
    rw [← card_wires_of_tree connected acyclic]
    push_cast
    ring
  refine ⟨wires, ⟨fun _ => q, equalArrays G K q, connected_build connected K q, ?_⟩, ?_⟩
  · simp [unitCost, count]
  · rintro _ ⟨d, t, h, rfl⟩
    rw [count, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.card_nsmul_le_sum _ _ _ fun e _ => ?_
    exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hq) (by exact_mod_cast wires d t h e)

/-- Both parts: the network on a connected graph, and the minimum for a tree. -/
theorem connected_networks [Nonempty V] (connected : IsConnected G) (K : Type*) [Field K] {q : ℕ}
    (hq : 1 ≤ q) :
    (∃ t : Arrays G K (fun _ => Fin q) (fun _ => Fin q), network G t = sharedLabel V K q) ∧
    (HasNoCycle G →
      IsLeast {c | ∃ (d : E → ℕ) (t : Arrays G K (fun _ => Fin q) (fun e => Fin (d e))),
        network G t = sharedLabel V K q ∧ c = unitCost d}
        ((Fintype.card V - 1 : ℝ) * Real.logb 2 q)) :=
  ⟨⟨_, connected_build connected K q⟩, fun acyclic => (tree_minimum connected acyclic K hq).2⟩

end Connected

/-! ## All cut bounds attained at once -/

section Attained

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) (K : Type*) [Field K] (X : E → Type*) [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)]

/-- The output label of a site lists one value for each of its wires. -/
abbrev Lists (v : V) : Type _ := ∀ e : {e // G.Meets v e}, X e

/-- The entry is `1` if the output label is the list of actual wire values. -/
def listArrays : Arrays G K (Lists G X) X := fun _ o s => if o = s then 1 else 0

/-- **The cut bound is attained at every cut by one network.** -/
theorem bound_attained [∀ e, Nonempty (X e)] (S : Finset V) :
    cutRank S (network G (listArrays G K X)) = crossingProduct G X S := by
  classical
  refine le_antisymm (rank_le_crossing_product S _) ?_
  let first : ∀ e, X e := fun e => Classical.arbitrary (X e)
  let extend : CrossingValues G S X → ∀ e, X e :=
    fun a e => if h : G.Crosses S e then a ⟨e, h⟩ else first e
  -- The row `r_a` and the column `c_b`.
  let row : CrossingValues G S X → ∀ v : {v // v ∈ S}, Lists G X v := fun a _ e => extend a e
  let column : CrossingValues G S X → ∀ v : {v // v ∉ S}, Lists G X v := fun b _ e => extend b e
  have entry : ∀ (o : ∀ v, Lists G X v), network G (listArrays G K X) o =
      ∑ x : ∀ e, X e, if ∀ v, o v = (fun e : {e // G.Meets v e} => x e) then 1 else 0 := fun o =>
    Finset.sum_congr rfl fun x _ => Fintype.prod_boole
  have identity : (flattening S (network G (listArrays G K X))).submatrix row column = 1 := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.one_apply, flattening, entry]
    have inside : ∀ v (hv : v ∈ S), joinLabels S (row a) (column b) v = fun e : {e // G.Meets v e} => extend a e :=
      fun v hv => joinLabels_mem S (row a) (column b) ⟨v, hv⟩
    have outside : ∀ v (hv : v ∉ S), joinLabels S (row a) (column b) v = fun e : {e // G.Meets v e} => extend b e :=
      fun v hv => joinLabels_notMem S (row a) (column b) ⟨v, hv⟩
    split_ifs with h
    · subst h
      have all : ∀ v, joinLabels S (row a) (column a) v = fun e : {e // G.Meets v e} => extend a e := fun v => by
        by_cases hv : v ∈ S
        exacts [inside v hv, outside v hv]
      rw [Fintype.sum_eq_single (extend a)]
      · exact ite_eq_left all
      · intro x hx
        refine ite_eq_right fun same => hx (funext fun e => ?_)
        exact (congrFun ((all (G.tail e)).symm.trans (same (G.tail e))) ⟨e, Or.inl rfl⟩).symm
    · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun same => h (funext fun e => ?_)
      -- The two ends of a crossing wire lie on different sides.
      have value : ∀ c : CrossingValues G S X, extend c e = c e := fun c => dite_eq_left e.2
      have left : ∀ v ∈ S, G.Meets v e → a e = x e := fun v hv he =>
        (value a).symm.trans (congrFun ((inside v hv).symm.trans (same v)) ⟨e, he⟩)
      have right : ∀ v ∉ S, G.Meets v e → b e = x e := fun v hv he =>
        (value b).symm.trans (congrFun ((outside v hv).symm.trans (same v)) ⟨e, he⟩)
      by_cases ht : G.tail e ∈ S
      · have hh : G.head e ∉ S := fun hh => e.2 (iff_of_true ht hh)
        exact (left _ ht (Or.inl rfl)).trans (right _ hh (Or.inr rfl)).symm
      · have hh : G.head e ∈ S := by
          by_contra hh
          exact e.2 (iff_of_false ht hh)
        exact (left _ hh (Or.inr rfl)).trans (right _ ht (Or.inl rfl)).symm
  have bound := Matrix.rank_submatrix_le (flattening S (network G (listArrays G K X))) row column
  rwa [identity, Matrix.rank_one, card_crossingValues] at bound

end Attained

/-! ## Costs from singleton cuts -/

section Costs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}

/-- Every wire has two ends, so it crosses exactly two of the singleton cuts. -/
theorem prod_singleton_cuts (X : E → Type*) [∀ e, Fintype (X e)] :
    ∏ v, crossingProduct G X {v} = (∏ e, Fintype.card (X e)) ^ 2 := by
  simp only [crossingProduct, Finset.prod_filter]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun e _ => ?_
  have ends : Finset.univ.filter (fun v => G.Crosses {v} e) = {G.tail e, G.head e} := by
    ext v
    have := G.no_loops e
    simp only [Multigraph.Crosses, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    grind
  rw [← Finset.prod_filter, ends, Finset.prod_const, Finset.card_pair (G.no_loops e)]

/-- On every graph with at least two sites, realizing the shared label costs at least
`(n/2) log₂ q`. -/
theorem half_sites_le_cost [Nontrivial V] [DecidableEq E] {K : Type*} [Field K] {q : ℕ}
    (hq : 1 ≤ q) (d : E → ℕ) (t : Arrays G K (fun _ => Fin q) (fun e => Fin (d e)))
    (h : network G t = sharedLabel V K q) :
    (Fintype.card V : ℝ) / 2 * Real.logb 2 q ≤ unitCost d := by
  have cuts : ∀ v, q ≤ crossingProduct G (fun e => Fin (d e)) {v} := fun v =>
    sharedLabel_le_crossing_product t h (Finset.singleton_nonempty v)
      ((exists_ne v).imp fun u hu => by simpa using hu)
  have product : q ^ Fintype.card V ≤ (∏ e, d e) ^ 2 := by
    have := Finset.prod_le_prod (s := Finset.univ) fun v _ => cuts v
    rw [prod_singleton_cuts, Finset.prod_const, Finset.card_univ] at this
    simpa using this
  have positive : ∀ e, d e ≠ 0 := by
    intro e zero
    rw [Finset.prod_eq_zero (Finset.mem_univ e) zero] at product
    have : 0 < q ^ Fintype.card V := pow_pos hq _
    simp at product
    omega
  have logs := Real.logb_le_logb_of_le (b := 2) one_lt_two
    (by exact_mod_cast pow_pos hq _) (Nat.cast_le (α := ℝ).mpr product)
  push_cast at logs
  rw [Real.logb_pow, Real.logb_pow, Real.logb_prod _ _ fun e _ => by exact_mod_cast positive e]
    at logs
  rw [unitCost]
  push_cast at logs
  linarith

/-- The cycle: wire `e` joins site `e` to the next site. -/
def cycleGraph (n : ℕ) [NeZero n] (hn : 2 ≤ n) : Multigraph (Fin n) (Fin n) where
  tail := id
  head := fun e => e + 1
  no_loops := fun e h => by
    have one := congrArg Fin.val (left_eq_add.mp (h : e = e + 1))
    simp [Nat.mod_eq_of_lt hn] at one

/-- The path that remains when one wire of the cycle is left out: wire `e` joins site `e` to the
next site, and nothing joins the last site to the first. -/
def lineGraph (n : ℕ) : Multigraph (Fin n) (Fin (n - 1)) where
  tail := fun e => ⟨e, by omega⟩
  head := fun e => ⟨e + 1, by omega⟩
  no_loops := fun e h => by simp at h

theorem lineGraph_connected (n : ℕ) : IsConnected (lineGraph n) := by
  -- Walk from the first site to site `k`.
  have walk : ∀ (k : ℕ) (hk : k < n), Linked (lineGraph n) Set.univ ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => .refl _
    | succ k ih =>
      exact fun hk => .trans _ _ _ (ih (by omega))
        (.rel _ _ ⟨⟨k, by omega⟩, Set.mem_univ _, rfl, rfl⟩)
  exact fun u v => .trans _ _ _ (.symm _ _ (walk u u.2)) (walk v v.2)

/-- Without wire `e`, no route leaves the sites up to `e`. -/
theorem lineGraph_hasNoCycle (n : ℕ) : HasNoCycle (lineGraph n) := by
  intro e link
  have same := link.eq (f := fun v : Fin n => v.val ≤ e.val) fun f hf => by
    have different : f.val ≠ e.val := fun h => hf (Fin.ext h)
    change (f.val ≤ e.val) = (f.val + 1 ≤ e.val)
    exact propext (by omega)
  have : e.val + 1 ≤ e.val := same.mp le_rfl
  omega

/-- **The cycle.** Two neighbouring wires are exactly those that cross a singleton cut. The
cost is at least `(n/2) log₂ q`. The least cost on the path is `(n - 1) log₂ q`, because the path
is a tree. For `q ≥ 2` this is always less than twice the bound. -/
theorem cycle_cost {n : ℕ} [NeZero n] (hn : 3 ≤ n) {q : ℕ} (hq : 1 ≤ q) :
    (∀ (K : Type*) [Field K] (d : Fin n → ℕ)
      (t : Arrays (cycleGraph n (by omega)) K (fun _ => Fin q) (fun e => Fin (d e))),
      network _ t = sharedLabel (Fin n) K q → (n : ℝ) / 2 * Real.logb 2 q ≤ unitCost d) ∧
    (∀ (K : Type*) [Field K], IsLeast {c | ∃ (d : Fin (n - 1) → ℕ)
      (t : Arrays (lineGraph n) K (fun _ => Fin q) (fun e => Fin (d e))),
      network _ t = sharedLabel (Fin n) K q ∧ c = unitCost d} ((n - 1 : ℝ) * Real.logb 2 q)) ∧
    (2 ≤ q → (n - 1 : ℝ) * Real.logb 2 q < 2 * ((n : ℝ) / 2 * Real.logb 2 q)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨?_, fun K _ => ?_, ?_⟩
  · intro K _ d t h
    simpa using half_sites_le_cost hq d t h
  · simpa using (tree_minimum (lineGraph_connected n) (lineGraph_hasNoCycle n) K hq).2
  · intro two_le
    have : 0 < Real.logb 2 q := Real.logb_pos one_lt_two (by exact_mod_cast two_le)
    linarith

/-- The complete graph: one wire for every pair of sites. -/
def completeGraph (n : ℕ) : Multigraph (Fin n) {p : Fin n × Fin n // p.1 < p.2} where
  tail := fun e => e.1.1
  head := fun e => e.1.2
  no_loops := fun e => e.2.ne

/-- Every network on the complete graph costs at least `(n/2) log₂ q`. -/
theorem complete_graph_lower {n : ℕ} (hn : 3 ≤ n) {q : ℕ} (hq : 1 ≤ q) (K : Type*) [Field K]
    (d : {p : Fin n × Fin n // p.1 < p.2} → ℕ)
    (t : Arrays (completeGraph n) K (fun _ => Fin q) (fun e => Fin (d e)))
    (h : network _ t = sharedLabel (Fin n) K q) :
    (n : ℝ) / 2 * Real.logb 2 q ≤ unitCost d := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  simpa using half_sites_le_cost hq d t h

/-- A cut with `s` sites on one side is crossed by `s (n - s)` wires. -/
theorem card_crossing_complete {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter ((completeGraph n).Crosses S)).card = S.card * (n - S.card) := by
  have pairs : (S ×ˢ Sᶜ).card = S.card * (n - S.card) := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have crosses : ∀ e, e ∈ Finset.univ.filter ((completeGraph n).Crosses S) ↔
      ¬(e.1.1 ∈ S ↔ e.1.2 ∈ S) := fun e => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ e)
  rw [← pairs]
  refine Finset.card_bij (fun e _ => if e.1.1 ∈ S then e.1 else e.1.swap) ?_ ?_ ?_
  · rintro ⟨⟨u, v⟩, lt⟩ he
    rw [crosses] at he
    by_cases hu : u ∈ S <;> simp_all
  · rintro ⟨⟨u, v⟩, lt⟩ he ⟨⟨u', v'⟩, lt'⟩ he' h
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    by_cases hu : u ∈ S <;> by_cases hu' : u' ∈ S <;> simp [hu, hu'] at h lt lt' <;>
      obtain ⟨rfl, rfl⟩ := h <;> first | exact ⟨rfl, rfl⟩ | exact absurd lt' lt.asymm
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_product, Finset.mem_compl] at h
    have ne : u ≠ v := fun h' => h.2 (h' ▸ h.1)
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨⟨(u, v), lt⟩, (crosses _).mpr (by simp [h.1, h.2]), by simp [h.1]⟩
    · exact ⟨⟨(v, u), lt⟩, (crosses _).mpr (by simp [h.1, h.2]), by simp [h.2]⟩

/-- **Cuts alone cannot do better.** Let every wire have dimension `p`, and let `q = pⁿ⁻¹`. All
cut inequalities hold, and the cost is exactly `(n/2) log₂ q`. So for `p ≥ 2` and `c > n/2`, these
dimensions satisfy every cut inequality and cost less than `c log₂ q`. -/
theorem complete_graph_sharp {n : ℕ} (hn : 3 ≤ n) {p : ℕ} (hp : 1 ≤ p) :
    let X : {p : Fin n × Fin n // p.1 < p.2} → Type := fun _ => Fin p
    let cost := unitCost fun _ : {p : Fin n × Fin n // p.1 < p.2} => p
    (∀ S : Finset (Fin n), crossingProduct (completeGraph n) X S = p ^ (S.card * (n - S.card))) ∧
    (∀ S : Finset (Fin n), S.Nonempty → (∃ v, v ∉ S) →
      p ^ (n - 1) ≤ crossingProduct (completeGraph n) X S) ∧
    cost = (n : ℝ) / 2 * Real.logb 2 (p ^ (n - 1) : ℕ) ∧
    ∀ c : ℝ, (n : ℝ) / 2 < c → 2 ≤ p → cost < c * Real.logb 2 (p ^ (n - 1) : ℕ) := by
  intro X cost
  have product : ∀ S : Finset (Fin n),
      crossingProduct (completeGraph n) X S = p ^ (S.card * (n - S.card)) := fun S => by
    simp only [crossingProduct, X, Fintype.card_fin, Finset.prod_const, card_crossing_complete]
  -- Each site meets `n - 1` wires, and each wire has two ends.
  have count : (p ^ (n - 1)) ^ n = (∏ _e : {p : Fin n × Fin n // p.1 < p.2}, p) ^ 2 := by
    have := prod_singleton_cuts (G := completeGraph n) X
    simpa [product, X] using this
  have exact_cost : cost = (n : ℝ) / 2 * Real.logb 2 (p ^ (n - 1) : ℕ) := by
    have logs := congrArg (fun m : ℕ => Real.logb 2 (m : ℝ)) count
    simp only [Nat.cast_pow, Nat.cast_prod] at logs
    simp only [Real.logb_pow] at logs
    rw [Real.logb_prod _ _ fun _ _ => by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hp)] at logs
    simp only [cost, unitCost, Nat.cast_pow, Real.logb_pow]
    push_cast at logs
    linarith
  refine ⟨product, fun S inside outside => ?_, exact_cost, fun c hc two_le => ?_⟩
  · rw [product]
    refine Nat.pow_le_pow_right hp ?_
    have one_le : 1 ≤ S.card := inside.card_pos
    have lt : S.card < n := by
      obtain ⟨v, hv⟩ := outside
      simpa using Finset.card_lt_univ_of_notMem hv
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le one_le
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt lt
    have : n - S.card = b + 1 := by omega
    rw [this, ha]
    have : (1 + a) * (b + 1) = a + b + 1 + a * b := by ring
    omega
  · rw [exact_cost]
    refine mul_lt_mul_of_pos_right hc (Real.logb_pos one_lt_two ?_)
    exact_mod_cast Nat.one_lt_pow (by omega) two_le

/-- Both parts together. -/
theorem complete_graph {n : ℕ} (hn : 3 ≤ n) :
    (∀ (q : ℕ), 1 ≤ q → ∀ (K : Type*) [Field K] (d : {p : Fin n × Fin n // p.1 < p.2} → ℕ)
      (t : Arrays (completeGraph n) K (fun _ => Fin q) (fun e => Fin (d e))),
      network _ t = sharedLabel (Fin n) K q → (n : ℝ) / 2 * Real.logb 2 q ≤ unitCost d) ∧
    ∀ c : ℝ, (n : ℝ) / 2 < c → ∃ (q : ℕ) (d : {p : Fin n × Fin n // p.1 < p.2} → ℕ),
      (∀ S : Finset (Fin n), S.Nonempty → (∃ v, v ∉ S) →
        q ≤ crossingProduct (completeGraph n) (fun e => Fin (d e)) S) ∧
      unitCost d < c * Real.logb 2 q := by
  refine ⟨fun q hq K _ d t h => complete_graph_lower hn hq K d t h, fun c hc => ?_⟩
  obtain ⟨-, cuts, -, cheaper⟩ := complete_graph_sharp hn (p := 2) one_le_two
  exact ⟨2 ^ (n - 1), fun _ => 2, cuts, cheaper c hc le_rfl⟩

end Costs

end ATG.Exercises.ChapterThree
