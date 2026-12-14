/-
  Theorem 16: Topological Sorting & Acyclicity Characterization of DAGs (Kahn 1962)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `exists_source_of_dag`: Every nonempty vertex subset of a finite DAG contains a source
     (a vertex with no incoming edges from within the subset).
  2. `isDAG_of_topoOrder`: Any finite directed graph admitting a topological ordering is a DAG.
  3. `topoOrder_of_isDAG`: Every finite DAG admits a topological ordering (constructed via
     Kahn's iterative source-peeling).
  4. `dag_iff_topoOrder`: Full iff characterization — a finite directed graph is acyclic if
     and only if it admits a topological ordering.
  5. `topoOrder_bijective`: Every topological ordering `pos : Fin n → Fin n` is a bijection.
-/

namespace Algorithms.TopologicalSortDAG

/-- A finite directed graph on vertex set `Fin n`. -/
structure DiGraph (n : Nat) where
  adj : Fin n → Fin n → Bool

/-- A non-empty directed walk (1 or more edges) from `u` to `v` in `G`. -/
inductive NonEmptyPath {n : Nat} (G : DiGraph n) : Fin n → Fin n → Prop where
  | single {u v : Fin n} : G.adj u v = true → NonEmptyPath G u v
  | cons {u w v : Fin n} : G.adj u w = true → NonEmptyPath G w v → NonEmptyPath G u v

/-- A directed graph has a cycle if some vertex has a non-empty directed walk to itself. -/
def HasCycle {n : Nat} (G : DiGraph n) : Prop :=
  ∃ v : Fin n, NonEmptyPath G v v

/-- A directed graph is a DAG (Directed Acyclic Graph) if it has no directed cycle. -/
def IsDAG {n : Nat} (G : DiGraph n) : Prop :=
  ¬ HasCycle G

/-- A topological ordering of `G` is an injective position map `pos : Fin n → Fin n`
    such that every directed edge `u → v` goes strictly forward (`pos u < pos v`). -/
def IsTopoOrder {n : Nat} (G : DiGraph n) (pos : Fin n → Fin n) : Prop :=
  (∀ u v : Fin n, pos u = pos v → u = v) ∧
  (∀ u v : Fin n, G.adj u v = true → (pos u).val < (pos v).val)

/-- A vertex `v` is a source within vertex subset `S` if `v ∈ S` and no vertex in `S`
    has a directed edge to `v`. -/
def IsSourceIn {n : Nat} (G : DiGraph n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → G.adj u v = false

/-! ### Finite Pigeonhole Principle and Bijectivity on `Fin n` -/

/-- Auxiliary: shift a `Fin (n + 1)` value avoiding `a` down into `Fin n`. -/
private def shrinkFin {n : Nat} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  if hlt : x.val < a.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ a.isLt)⟩
  else
    ⟨x.val - 1, by
      have hgt : a.val < x.val := by
        have hne : x.val ≠ a.val := fun heq => h (Fin.ext heq)
        omega
      omega⟩

private theorem shrinkFin_inj {n : Nat} (a x y : Fin (n + 1)) (hx : x ≠ a) (hy : y ≠ a)
    (heq : shrinkFin a x hx = shrinkFin a y hy) : x = y := by
  unfold shrinkFin at heq
  split at heq <;> split at heq
  · exact Fin.ext (by simpa using congrArg Fin.val heq)
  · exfalso
    have hgt : a.val < y.val := by
      have hne : y.val ≠ a.val := fun h => hy (Fin.ext h)
      omega
    have hv : x.val = y.val - 1 := congrArg Fin.val heq
    omega
  · exfalso
    have hgt : a.val < x.val := by
      have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
      omega
    have hv : x.val - 1 = y.val := congrArg Fin.val heq
    omega
  · have hgtx : a.val < x.val := by
      have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
      omega
    have hgty : a.val < y.val := by
      have hne : y.val ≠ a.val := fun h => hy (Fin.ext h)
      omega
    have hv : x.val - 1 = y.val - 1 := congrArg Fin.val heq
    exact Fin.ext (by omega)

/-- Pigeonhole Principle: any function `f : Fin (n + 1) → Fin n` has a collision `i < j`
    with `f i = f j`. -/
theorem pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let a : Fin (n + 1) := f last
    by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = a
    · rcases hhit with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
    · have hne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ a := by
        intro i heq
        exact hhit ⟨i, heq⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        shrinkFin a (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
      rcases pigeonhole g with ⟨i, j, hij, hgeq⟩
      have hfeq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        shrinkFin_inj a _ _ (hne i) (hne j) hgeq
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, hfeq⟩

/-- Any injective function `f : Fin n → Fin n` is surjective. -/
theorem fin_surjective_of_injective {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ u v : Fin n, f u = f v → u = v) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  apply Classical.byContradiction
  intro hno
  have hne : ∀ x : Fin n, f x ≠ y := fun x h => hno ⟨x, h⟩
  match n with
  | 0 => exact Fin.elim0 y
  | m + 1 =>
    let g : Fin (m + 1) → Fin m := fun x => shrinkFin y (f x) (hne x)
    rcases pigeonhole g with ⟨i, j, hij, hgeq⟩
    have hfeq := shrinkFin_inj y (f i) (f j) (hne i) (hne j) hgeq
    have heq := hinj i j hfeq
    exact Nat.ne_of_lt hij (congrArg Fin.val heq)

/-- Every topological ordering `pos : Fin n → Fin n` is a bijection. -/
theorem topoOrder_bijective {n : Nat} {G : DiGraph n} {pos : Fin n → Fin n}
    (h : IsTopoOrder G pos) :
    (∀ u v : Fin n, pos u = pos v → u = v) ∧ (∀ y : Fin n, ∃ x : Fin n, pos x = y) :=
  ⟨h.1, fin_surjective_of_injective pos h.1⟩

/-! ### Forward Direction: Topological Ordering Implies Acyclicity -/

private theorem path_pos_lt {n : Nat} {G : DiGraph n} {pos : Fin n → Fin n}
    (h : IsTopoOrder G pos) {u v : Fin n} (hp : NonEmptyPath G u v) :
    (pos u).val < (pos v).val := by
  induction hp with
  | single hadj => exact h.2 _ _ hadj
  | cons hadj _ ih => exact Nat.lt_trans (h.2 _ _ hadj) ih

/-- If a finite directed graph admits a topological ordering, then it is a DAG. -/
theorem isDAG_of_topoOrder {n : Nat} {G : DiGraph n} {pos : Fin n → Fin n}
    (h : IsTopoOrder G pos) : IsDAG G := by
  intro ⟨v, hp⟩
  exact Nat.lt_irrefl (pos v).val (path_pos_lt h hp)

/-! ### Source Existence in Nonempty Subsets of a DAG -/

/-- Every nonempty vertex subset of a finite DAG contains a source vertex
    (in-degree 0 within the subset). -/
theorem exists_source_of_dag {n : Nat} (G : DiGraph n) (hdag : IsDAG G)
    (S : Fin n → Bool) (hne : ∃ v : Fin n, S v = true) :
    ∃ v : Fin n, IsSourceIn G S v := by
  apply Classical.byContradiction
  intro hno
  -- Every vertex in S has an incoming neighbor in S
  have hpred : ∀ v : Fin n, S v = true → ∃ u : Fin n, S u = true ∧ G.adj u v = true := by
    intro v hv
    apply Classical.byContradiction
    intro hnou
    apply hno
    refine ⟨v, hv, ?_⟩
    intro u hu
    cases hadj : G.adj u v
    · rfl
    · exfalso; exact hnou ⟨u, hu, hadj⟩
  rcases hne with ⟨v0, hv0⟩
  -- Build a backward chain seq : Nat → { v : Fin n // S v = true }
  let step : { v : Fin n // S v = true } → { v : Fin n // S v = true } := fun ⟨v, hv⟩ =>
    let hex := hpred v hv
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hstep_adj : ∀ x : { v : Fin n // S v = true }, G.adj (step x).val x.val = true := by
    intro ⟨v, hv⟩
    exact (Classical.choose_spec (hpred v hv)).2
  let chain : Nat → { v : Fin n // S v = true } := fun k =>
    Nat.rec ⟨v0, hv0⟩ (fun _ acc => step acc) k
  -- For i < j, there is a NonEmptyPath from (chain j).val to (chain i).val
  have hpath : ∀ (d i : Nat), NonEmptyPath G (chain (i + d + 1)).val (chain i).val := by
    intro d
    induction d with
    | zero =>
      intro i
      exact NonEmptyPath.single (hstep_adj (chain i))
    | succ d ih =>
      intro i
      have heq : i + (d + 1) + 1 = (i + d + 1) + 1 := by omega
      rw [heq]
      exact NonEmptyPath.cons (hstep_adj (chain (i + d + 1))) (ih i)
  -- Apply Pigeonhole Principle to the first n + 1 vertices of the chain
  let f : Fin (n + 1) → Fin n := fun k => (chain k.val).val
  rcases pigeonhole f with ⟨i, j, hij, hfeq⟩
  have hdecomp : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
  have hp : NonEmptyPath G (chain j.val).val (chain i.val).val := by
    rw [hdecomp]
    exact hpath (j.val - i.val - 1) i.val
  have hcyc : NonEmptyPath G (f i) (f i) := by
    have : f j = f i := hfeq.symm
    simpa [f, this] using hp
  exact hdag ⟨f i, hcyc⟩

/-! ### Counting Active Vertices & Kahn's Source-Peeling Construction -/

/-- Count how many vertices `v : Fin n` with `v.val < k` satisfy `S v = true`. -/
private def countBelow {n : Nat} (S : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countBelow S k (Nat.le_of_succ_le hk) + if S ⟨k, hk⟩ then 1 else 0

/-- Cardinality of a vertex subset `S : Fin n → Bool`. -/
private def card {n : Nat} (S : Fin n → Bool) : Nat :=
  countBelow S n (Nat.le_refl n)

private theorem countBelow_le {n : Nat} (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countBelow S k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    unfold countBelow
    have ih := countBelow_le S k (Nat.le_of_succ_le hk)
    split <;> omega

private theorem card_le {n : Nat} (S : Fin n → Bool) : card S ≤ n :=
  countBelow_le S n (Nat.le_refl n)

private theorem countBelow_allTrue {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), countBelow (fun _ : Fin n => true) k hk = k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countBelow
    rw [countBelow_allTrue k (Nat.le_of_succ_le hk)]
    simp

private theorem card_allTrue (n : Nat) : card (fun _ : Fin n => true) = n :=
  countBelow_allTrue n (Nat.le_refl n)

private theorem countBelow_zero_imp {n : Nat} (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), countBelow S k hk = 0 →
    ∀ (v : Fin n), v.val < k → S v = false
  | 0, _, _, v, hv => absurd hv (Nat.not_lt_zero v.val)
  | k + 1, hk, hzero, v, hv => by
    unfold countBelow at hzero
    by_cases heq : v.val = k
    · have hveq : v = ⟨k, hk⟩ := Fin.ext heq
      rw [hveq]
      cases hSk : S ⟨k, hk⟩
      · rfl
      · simp [hSk] at hzero
    · have hlt : v.val < k := by omega
      have hz' : countBelow S k (Nat.le_of_succ_le hk) = 0 := by
        split at hzero <;> omega
      exact countBelow_zero_imp S k (Nat.le_of_succ_le hk) hz' v hlt

private theorem exists_true_of_countBelow_pos {n : Nat} (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < countBelow S k hk → ∃ v : Fin n, S v = true
  | 0, _, hpos => absurd hpos (Nat.lt_irrefl 0)
  | k + 1, hk, hpos => by
    unfold countBelow at hpos
    cases hSk : S ⟨k, hk⟩
    · simp [hSk] at hpos
      exact exists_true_of_countBelow_pos S k (Nat.le_of_succ_le hk) hpos
    · exact ⟨⟨k, hk⟩, hSk⟩

private theorem exists_true_of_card_pos {n : Nat} (S : Fin n → Bool) (h : 0 < card S) :
    ∃ v : Fin n, S v = true :=
  exists_true_of_countBelow_pos S n (Nat.le_refl n) h

/-- Removing a vertex `v0` from `S`. -/
private def removeVert {n : Nat} (S : Fin n → Bool) (v0 : Fin n) : Fin n → Bool :=
  fun v => if v == v0 then false else S v

private theorem countBelow_removeVert_lt {n : Nat} (S : Fin n → Bool) (v0 : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ v0.val →
    countBelow (removeVert S v0) k hk = countBelow S k hk
  | 0, _, _ => rfl
  | k + 1, hk, hle => by
    unfold countBelow
    rw [countBelow_removeVert_lt S v0 k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hle)]
    have hne : (⟨k, hk⟩ : Fin n) ≠ v0 := fun heq => by
      have : k = v0.val := congrArg Fin.val heq
      omega
    simp [removeVert, beq_false_of_ne hne]

private theorem countBelow_removeVert_ge {n : Nat} (S : Fin n → Bool) (v0 : Fin n)
    (hv0 : S v0 = true) :
    ∀ (k : Nat) (hk : k ≤ n), v0.val < k →
    countBelow (removeVert S v0) k hk + 1 = countBelow S k hk
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero v0.val)
  | k + 1, hk, hlt => by
    unfold countBelow
    by_cases heq : k = v0.val
    · have hveq : (⟨k, hk⟩ : Fin n) = v0 := Fin.ext heq
      have hleft := countBelow_removeVert_lt S v0 k (Nat.le_of_succ_le hk) (Nat.le_of_eq heq)
      rw [hleft, hveq]
      simp [removeVert, hv0]
    · have hlt' : v0.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin n) ≠ v0 := fun h => heq (congrArg Fin.val h)
      have ih := countBelow_removeVert_ge S v0 hv0 k (Nat.le_of_succ_le hk) hlt'
      simp [removeVert, beq_false_of_ne hne]
      split <;> omega

private theorem card_removeVert {n : Nat} (S : Fin n → Bool) (v0 : Fin n) (hv0 : S v0 = true) :
    card (removeVert S v0) + 1 = card S :=
  countBelow_removeVert_ge S v0 hv0 n (Nat.le_refl n) v0.isLt

/-- Kahn's source-peeling recursion: given an active subset `S` of cardinality `m`,
    constructs a partial position map `pos : Fin n → Fin n` that assigns each `v ∈ S`
    a distinct position in `[n - m, n)` respecting all edges within `S`. -/
private theorem kahn_peel {n : Nat} (G : DiGraph n) (hdag : IsDAG G) :
    ∀ (m : Nat) (S : Fin n → Bool), card S = m →
    ∃ pos : Fin n → Fin n,
      (∀ v : Fin n, S v = true → n - m ≤ (pos v).val) ∧
      (∀ u v : Fin n, S u = true → S v = true → pos u = pos v → u = v) ∧
      (∀ u v : Fin n, S u = true → S v = true → G.adj u v = true → (pos u).val < (pos v).val)
  | 0, S, hcard => by
    have hnone : ∀ v : Fin n, S v = false :=
      fun v => countBelow_zero_imp S n (Nat.le_refl n) hcard v v.isLt
    refine ⟨id, ?_, ?_, ?_⟩
    · intro v hv; rw [hnone v] at hv; exact Bool.noConfusion hv
    · intro u _ hu; rw [hnone u] at hu; exact Bool.noConfusion hu
    · intro u _ hu; rw [hnone u] at hu; exact Bool.noConfusion hu
  | m + 1, S, hcard => by
    have hpos : 0 < card S := by omega
    have hne : ∃ v : Fin n, S v = true := exists_true_of_card_pos S hpos
    rcases exists_source_of_dag G hdag S hne with ⟨v0, hv0S, hv0src⟩
    let S' := removeVert S v0
    have hcard' : card S' = m := by
      have h := card_removeVert S v0 hv0S
      change card S' + 1 = card S at h
      omega
    rcases kahn_peel G hdag m S' hcard' with ⟨pos', hlb', hinj', hedge'⟩
    have hm_le : m + 1 ≤ n := by
      have := card_le S
      omega
    let k0 : Fin n := ⟨n - (m + 1), by omega⟩
    let pos : Fin n → Fin n := fun v => if v = v0 then k0 else pos' v
    have hmemS' : ∀ v : Fin n, S v = true → v ≠ v0 → S' v = true := by
      intro v hv hne'
      simp [S', removeVert, beq_false_of_ne hne', hv]
    refine ⟨pos, ?_, ?_, ?_⟩
    · -- Lower bound: n - (m + 1) ≤ (pos v).val
      intro v hv
      by_cases hvv0 : v = v0
      · simp [pos, hvv0, k0]
      · simp [pos, hvv0]
        have h := hlb' v (hmemS' v hv hvv0)
        omega
    · -- Injectivity on S
      intro u v hu hv heq
      by_cases hu0 : u = v0 <;> by_cases hv0 : v = v0
      · exact hu0.trans hv0.symm
      · exfalso
        simp [pos, hu0, hv0] at heq
        have h := hlb' v (hmemS' v hv hv0)
        have hk0 : k0.val = (pos' v).val := congrArg Fin.val heq
        simp [k0] at hk0
        omega
      · exfalso
        simp [pos, hu0, hv0] at heq
        have h := hlb' u (hmemS' u hu hu0)
        have hk0 : (pos' u).val = k0.val := congrArg Fin.val heq
        simp [k0] at hk0
        omega
      · simp [pos, hu0, hv0] at heq
        exact hinj' u v (hmemS' u hu hu0) (hmemS' v hv hv0) heq
    · -- Edge order preservation on S
      intro u v hu hv hadj
      by_cases hu0 : u = v0 <;> by_cases hv0 : v = v0
      · exfalso
        rw [hu0, hv0] at hadj
        exact hdag ⟨v0, NonEmptyPath.single hadj⟩
      · simp [pos, hu0, hv0, k0]
        have h := hlb' v (hmemS' v hv hv0)
        omega
      · exfalso
        subst hv0
        have hfalse := hv0src u hu
        rw [hfalse] at hadj
        exact Bool.noConfusion hadj
      · simp [pos, hu0, hv0]
        exact hedge' u v (hmemS' u hu hu0) (hmemS' v hv hv0) hadj

/-- Every finite DAG admits a topological ordering (Kahn's algorithm). -/
theorem topoOrder_of_isDAG {n : Nat} (G : DiGraph n) (hdag : IsDAG G) :
    ∃ pos : Fin n → Fin n, IsTopoOrder G pos := by
  let S_all : Fin n → Bool := fun _ => true
  rcases kahn_peel G hdag n S_all (card_allTrue n) with ⟨pos, _, hinj, hedge⟩
  exact ⟨pos, fun u v h => hinj u v rfl rfl h, fun u v h => hedge u v rfl rfl h⟩

/-! ### Main Characterization Theorem -/

/-- Kahn's Acyclicity Characterization (1962):
    A finite directed graph is acyclic (a DAG) if and only if it admits a topological ordering. -/
theorem dag_iff_topoOrder {n : Nat} (G : DiGraph n) :
    IsDAG G ↔ ∃ pos : Fin n → Fin n, IsTopoOrder G pos :=
  ⟨topoOrder_of_isDAG G, fun ⟨_, h⟩ => isDAG_of_topoOrder h⟩

#print axioms exists_source_of_dag
#print axioms isDAG_of_topoOrder
#print axioms topoOrder_of_isDAG
#print axioms dag_iff_topoOrder
#print axioms topoOrder_bijective

end Algorithms.TopologicalSortDAG
