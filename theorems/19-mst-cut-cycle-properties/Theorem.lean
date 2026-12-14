/-
  Theorem 19: Minimum Spanning Trees — Cut Property, Cycle Property & Kruskal/Prim Optimality
  (Borůvka 1926, Kruskal 1956, Prim 1957)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `tree_exchange`: Fundamental spanning-tree exchange lemma — adding a non-tree edge `e`
     and removing any tree edge `f` that separates `e`'s endpoints yields a new spanning tree
     with `totalWeight T' + weight f = totalWeight T + weight e`.
  2. `cut_property_exists`: A minimum-weight edge crossing any cut belongs to some MST.
  3. `cut_property_unique`: A strictly minimum-weight edge crossing any cut belongs to every MST.
  4. `cycle_property`: A strictly heaviest edge on any simple cycle belongs to no MST.
  5. `safe_edge_of_min_cut`: Soundness of greedy safe-edge addition (unifying Kruskal's and
     Prim's algorithms): if `A` is a subset of some MST respecting cut `S`, and `e` is a
     minimum-weight edge crossing `S`, then `A ∪ {e}` is a subset of some MST.
-/

namespace Algorithms.MSTCutCycle

/-- A weighted undirected simple graph on vertex set `Fin n`. -/
structure WGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  weight : Fin n → Fin n → Nat
  adj_symm : ∀ u v : Fin n, adj u v = adj v u
  adj_irrefl : ∀ u : Fin n, adj u u = false
  weight_symm : ∀ u v : Fin n, weight u v = weight v u

/-- An undirected edge set on `Fin n`, represented by its symmetric loopless adjacency indicator. -/
abbrev EdgeSet (n : Nat) := Fin n → Fin n → Bool

def IsUndirected {n : Nat} (E : EdgeSet n) : Prop :=
  (∀ u v : Fin n, E u v = E v u) ∧ (∀ u : Fin n, E u u = false)

def IsSubgraph {n : Nat} (E : EdgeSet n) (G : WGraph n) : Prop :=
  ∀ u v : Fin n, E u v = true → G.adj u v = true

def EdgeSubset {n : Nat} (A B : EdgeSet n) : Prop :=
  ∀ u v : Fin n, A u v = true → B u v = true

/-- Same unordered pair `{u, v} = {a, b}`. -/
def sameEdge {n : Nat} (u v a b : Fin n) : Bool :=
  (u == a && v == b) || (u == b && v == a)

/-- Add undirected edge `{a, b}` to `E`. -/
def addEdge {n : Nat} (E : EdgeSet n) (a b : Fin n) : EdgeSet n :=
  fun u v => E u v || sameEdge u v a b

/-- Remove undirected edge `{a, b}` from `E`. -/
def removeEdge {n : Nat} (E : EdgeSet n) (a b : Fin n) : EdgeSet n :=
  fun u v => E u v && !sameEdge u v a b

/-- Swap tree edge `{c, d}` out and non-tree edge `{a, b}` in. -/
def swapEdge {n : Nat} (T : EdgeSet n) (a b c d : Fin n) : EdgeSet n :=
  addEdge (removeEdge T c d) a b

/-! ### Reachability, Connectedness, and Spanning Trees -/

/-- Reachability (undirected paths) in edge set `E`. -/
inductive Reachable {n : Nat} (E : EdgeSet n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable E u u
  | step {u v w : Fin n} : Reachable E u v → E v w = true → Reachable E u w

theorem Reachable.trans {n : Nat} {E : EdgeSet n} {u v w : Fin n}
    (h1 : Reachable E u v) (h2 : Reachable E v w) : Reachable E u w := by
  induction h2 with
  | refl => exact h1
  | step _ hedge ih => exact Reachable.step ih hedge

theorem Reachable.symm {n : Nat} {E : EdgeSet n} (hsymm : ∀ x y, E x y = E y x)
    {u v : Fin n} (h : Reachable E u v) : Reachable E v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hprev hedge ih =>
    rename_i v' w'
    have hedge' : E w' v' = true := by rw [hsymm]; exact hedge
    exact Reachable.trans (Reachable.step (Reachable.refl _) hedge') ih

theorem Reachable.mono {n : Nat} {E1 E2 : EdgeSet n} (hsub : EdgeSubset E1 E2)
    {u v : Fin n} (h : Reachable E1 u v) : Reachable E2 u v := by
  induction h with
  | refl => exact Reachable.refl _
  | step _ hedge ih => exact Reachable.step ih (hsub _ _ hedge)

def IsConnected {n : Nat} (E : EdgeSet n) : Prop :=
  ∀ u v : Fin n, Reachable E u v

/-- A spanning tree of `G` is a connected undirected spanning subgraph in which every edge
    is a bridge (equivalently, connected and acyclic / minimal connected spanning subgraph). -/
structure IsSpanningTree {n : Nat} (G : WGraph n) (T : EdgeSet n) : Prop where
  undirected : IsUndirected T
  subgraph : IsSubgraph T G
  connected : IsConnected T
  acyclic : ∀ u v : Fin n, T u v = true → ¬ Reachable (removeEdge T u v) u v

/-! ### Total Weight of an Undirected Edge Set -/

/-- Sum weights of edges `(i, j)` with `i < j` and `j < k` for a fixed `i`. -/
private def rowWeight {n : Nat} (G : WGraph n) (E : EdgeSet n) (i : Fin n) :
    (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    rowWeight G E i k (Nat.le_of_succ_le hk) +
    if i.val < k ∧ E i ⟨k, hk⟩ = true then G.weight i ⟨k, hk⟩ else 0

/-- Sum weights of all undirected edges `(i, j)` with `i < j` and `i < r`. -/
private def totalWeightBelow {n : Nat} (G : WGraph n) (E : EdgeSet n) :
    (r : Nat) → r ≤ n → Nat
  | 0, _ => 0
  | r + 1, hr =>
    totalWeightBelow G E r (Nat.le_of_succ_le hr) +
    rowWeight G E ⟨r, hr⟩ n (Nat.le_refl n)

/-- Total weight of all undirected edges in `E`. -/
def totalWeight {n : Nat} (G : WGraph n) (E : EdgeSet n) : Nat :=
  totalWeightBelow G E n (Nat.le_refl n)

/-- `T` is a Minimum Spanning Tree (MST) of `G`. -/
def IsMST {n : Nat} (G : WGraph n) (T : EdgeSet n) : Prop :=
  IsSpanningTree G T ∧ ∀ T' : EdgeSet n, IsSpanningTree G T' → totalWeight G T ≤ totalWeight G T'

/-! ### Basic `sameEdge`, `addEdge`, `removeEdge` Lemmas -/

theorem sameEdge_iff {n : Nat} (u v a b : Fin n) :
    sameEdge u v a b = true ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  simp [sameEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem sameEdge_symm {n : Nat} (u v a b : Fin n) :
    sameEdge u v a b = sameEdge v u a b := by
  cases h : sameEdge u v a b
  · cases h2 : sameEdge v u a b
    · rfl
    · rw [sameEdge_iff] at h2
      have : sameEdge u v a b = true := by
        rw [sameEdge_iff]; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rw [h] at this; exact Bool.noConfusion this
  · rw [sameEdge_iff] at h
    symm; rw [sameEdge_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem sameEdge_self_false {n : Nat} {a b : Fin n} (hne : a ≠ b) (u : Fin n) :
    sameEdge u u a b = false := by
  cases h : sameEdge u u a b
  · rfl
  · rw [sameEdge_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans h2) hne
    · exact absurd (h2.symm.trans h1) hne

theorem addEdge_undirected {n : Nat} {E : EdgeSet n} {a b : Fin n}
    (hu : IsUndirected E) (hne : a ≠ b) : IsUndirected (addEdge E a b) := by
  refine ⟨?_, ?_⟩
  · intro u v; simp only [addEdge, hu.1 u v, sameEdge_symm]
  · intro u; simp only [addEdge, hu.2 u, sameEdge_self_false hne u]; rfl

theorem removeEdge_undirected {n : Nat} {E : EdgeSet n} {a b : Fin n}
    (hu : IsUndirected E) : IsUndirected (removeEdge E a b) := by
  refine ⟨?_, ?_⟩
  · intro u v; simp only [removeEdge, hu.1 u v, sameEdge_symm]
  · intro u; simp only [removeEdge, hu.2 u]; rfl

/-! ### Weight Accounting for `addEdge` and `removeEdge` -/

private theorem rowWeight_eq_of_eq {n : Nat} (G : WGraph n) (E1 E2 : EdgeSet n) (i : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      (∀ j : Fin n, i.val < j.val → j.val < k → E1 i j = E2 i j) →
      rowWeight G E1 i k hk = rowWeight G E2 i k hk
  | 0, _, _ => rfl
  | k + 1, hk, heq => by
    unfold rowWeight
    rw [rowWeight_eq_of_eq G E1 E2 i k (Nat.le_of_succ_le hk) (fun j h1 h2 => heq j h1 (Nat.lt_succ_of_lt h2))]
    by_cases hlt : i.val < k
    · have h := heq ⟨k, hk⟩ hlt (Nat.lt_succ_self k)
      simp [hlt, h]
    · simp [hlt]

private theorem rowWeight_add_single {n : Nat} (G : WGraph n) (E : EdgeSet n)
    (a b : Fin n) (hlt : a.val < b.val) (hnot : E a b = false) :
    ∀ (k : Nat) (hk : k ≤ n),
      (b.val < k → rowWeight G (addEdge E a b) a k hk = rowWeight G E a k hk + G.weight a b) ∧
      (k ≤ b.val → rowWeight G (addEdge E a b) a k hk = rowWeight G E a k hk)
  | 0, _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk => by
    have ih := rowWeight_add_single G E a b hlt hnot k (Nat.le_of_succ_le hk)
    constructor
    · intro hbk
      unfold rowWeight
      by_cases heq : k = b.val
      · have hkb : (⟨k, hk⟩ : Fin n) = b := Fin.ext heq
        rw [ih.2 (Nat.le_of_eq heq), hkb]
        have hsame : sameEdge a b a b = true := by rw [sameEdge_iff]; exact Or.inl ⟨rfl, rfl⟩
        have hlt_k : a.val < k := by omega
        simp [addEdge, hsame, hlt_k, hnot]
      · have hbk' : b.val < k := by omega
        have hne : (⟨k, hk⟩ : Fin n) ≠ b := fun h => heq (congrArg Fin.val h)
        have hsame : sameEdge a ⟨k, hk⟩ a b = false := by
          cases hs : sameEdge a ⟨k, hk⟩ a b
          · rfl
          · rw [sameEdge_iff] at hs
            rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h2 hne
            · have : a.val = b.val := congrArg Fin.val h1
              omega
        rw [ih.1 hbk']
        simp only [addEdge, hsame, Bool.or_false]
        split <;> omega
    · intro hkb
      unfold rowWeight
      rw [ih.2 (Nat.le_of_succ_le hkb)]
      have hne : (⟨k, hk⟩ : Fin n) ≠ b := fun h => by
        have : k = b.val := congrArg Fin.val h; omega
      have hsame : sameEdge a ⟨k, hk⟩ a b = false := by
        cases hs : sameEdge a ⟨k, hk⟩ a b
        · rfl
        · rw [sameEdge_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2 hne
          · have : a.val = b.val := congrArg Fin.val h1; omega
      simp [addEdge, hsame]

private theorem totalWeightBelow_add_ordered {n : Nat} (G : WGraph n) (E : EdgeSet n)
    (a b : Fin n) (hlt : a.val < b.val) (hnot : E a b = false) :
    ∀ (r : Nat) (hr : r ≤ n),
      (a.val < r → totalWeightBelow G (addEdge E a b) r hr = totalWeightBelow G E r hr + G.weight a b) ∧
      (r ≤ a.val → totalWeightBelow G (addEdge E a b) r hr = totalWeightBelow G E r hr)
  | 0, _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | r + 1, hr => by
    have ih := totalWeightBelow_add_ordered G E a b hlt hnot r (Nat.le_of_succ_le hr)
    have hrow_other : ∀ (i : Fin n), i ≠ a →
        rowWeight G (addEdge E a b) i n (Nat.le_refl n) = rowWeight G E i n (Nat.le_refl n) := by
      intro i hine
      apply rowWeight_eq_of_eq
      intro j hij _
      have hsame : sameEdge i j a b = false := by
        cases hs : sameEdge i j a b
        · rfl
        · rw [sameEdge_iff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd h1 hine
          · have : i.val = b.val := congrArg Fin.val h1
            have : j.val = a.val := congrArg Fin.val h2
            omega
      simp [addEdge, hsame]
    constructor
    · intro har
      unfold totalWeightBelow
      by_cases heq : r = a.val
      · have hra : (⟨r, hr⟩ : Fin n) = a := Fin.ext heq
        rw [ih.2 (Nat.le_of_eq heq), hra]
        rw [(rowWeight_add_single G E a b hlt hnot n (Nat.le_refl n)).1 b.isLt]
        omega
      · have har' : a.val < r := by omega
        have hne : (⟨r, hr⟩ : Fin n) ≠ a := fun h => heq (congrArg Fin.val h)
        rw [ih.1 har', hrow_other ⟨r, hr⟩ hne]
        omega
    · intro hra
      unfold totalWeightBelow
      have hne : (⟨r, hr⟩ : Fin n) ≠ a := fun h => by
        have : r = a.val := congrArg Fin.val h; omega
      rw [ih.2 (Nat.le_of_succ_le hra), hrow_other ⟨r, hr⟩ hne]

theorem totalWeight_addEdge {n : Nat} (G : WGraph n) (E : EdgeSet n)
    (hu : IsUndirected E) {a b : Fin n} (hne : a ≠ b) (hnot : E a b = false) :
    totalWeight G (addEdge E a b) = totalWeight G E + G.weight a b := by
  by_cases hlt : a.val < b.val
  · exact (totalWeightBelow_add_ordered G E a b hlt hnot n (Nat.le_refl n)).1 a.isLt
  · have hlt' : b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    have hnot' : E b a = false := by rw [hu.1]; exact hnot
    have heq_add : addEdge E a b = addEdge E b a := by
      funext u v
      simp only [addEdge]
      congr 1
      cases h1 : sameEdge u v a b <;> cases h2 : sameEdge u v b a
      · rfl
      · rw [sameEdge_iff] at h2
        have : sameEdge u v a b = true := by rw [sameEdge_iff]; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [h1] at this; exact Bool.noConfusion this
      · rw [sameEdge_iff] at h1
        have : sameEdge u v b a = true := by rw [sameEdge_iff]; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [h2] at this; exact Bool.noConfusion this
      · rfl
    rw [heq_add, G.weight_symm a b]
    exact (totalWeightBelow_add_ordered G E b a hlt' hnot' n (Nat.le_refl n)).1 b.isLt

theorem totalWeight_removeEdge {n : Nat} (G : WGraph n) (E : EdgeSet n)
    (hu : IsUndirected E) {a b : Fin n} (hmem : E a b = true) :
    totalWeight G (removeEdge E a b) + G.weight a b = totalWeight G E := by
  have hne : a ≠ b := by
    intro heq; subst heq; rw [hu.2] at hmem; exact Bool.noConfusion hmem
  have hnot : removeEdge E a b a b = false := by
    have hs : sameEdge a b a b = true := by rw [sameEdge_iff]; exact Or.inl ⟨rfl, rfl⟩
    simp [removeEdge, hs]
  have hreadd : addEdge (removeEdge E a b) a b = E := by
    funext u v
    cases hs : sameEdge u v a b
    · simp [addEdge, removeEdge, hs]
    · simp only [addEdge, removeEdge, hs, Bool.not_true, Bool.and_false, Bool.false_or]
      rw [sameEdge_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmem.symm
      · rw [hu.1]; exact hmem.symm
  have hadd := totalWeight_addEdge G (removeEdge E a b) (removeEdge_undirected hu) hne hnot
  rw [hreadd] at hadd
  exact hadd.symm

/-! ### Component Dichotomy and Spanning-Tree Exchange Lemma -/

/-- Removing a tree edge `(c, d)` partitions the vertices into `c`'s component and `d`'s component. -/
theorem reachable_removeEdge_dichotomy {n : Nat} {T : EdgeSet n}
    (hconn : IsConnected T) (c d x : Fin n) :
    Reachable (removeEdge T c d) c x ∨ Reachable (removeEdge T c d) d x := by
  have hpath := hconn c x
  induction hpath with
  | refl => exact Or.inl (Reachable.refl c)
  | step hprev hedge ih =>
    rename_i u v
    cases hsame : sameEdge u v c d
    · have hedge' : removeEdge T c d u v = true := by
        simp [removeEdge, hedge, hsame]
      rcases ih with hc | hd
      · exact Or.inl (Reachable.step hc hedge')
      · exact Or.inr (Reachable.step hd hedge')
    · rw [sameEdge_iff] at hsame
      rcases hsame with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)

/-- Any path in `E ∪ {a, b}` either avoids `{a, b}` or crosses `{a, b}` between `a` and `b`. -/
theorem reachable_addEdge_dichotomy {n : Nat} {E : EdgeSet n} {a b x y : Fin n}
    (h : Reachable (addEdge E a b) x y) :
    Reachable E x y ∨
    (Reachable E x a ∧ Reachable E b y) ∨
    (Reachable E x b ∧ Reachable E a y) := by
  induction h with
  | refl => exact Or.inl (Reachable.refl _)
  | step hprev hedge ih =>
    rename_i u v
    simp only [addEdge, Bool.or_eq_true] at hedge
    rcases hedge with hE | hsame
    · rcases ih with hxy | ⟨hxa, hbu⟩ | ⟨hxb, hau⟩
      · exact Or.inl (Reachable.step hxy hE)
      · exact Or.inr (Or.inl ⟨hxa, Reachable.step hbu hE⟩)
      · exact Or.inr (Or.inr ⟨hxb, Reachable.step hau hE⟩)
    · rw [sameEdge_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hxa | ⟨hxa, _⟩ | ⟨hxb, _⟩
        · exact Or.inr (Or.inl ⟨hxa, Reachable.refl _⟩)
        · exact Or.inr (Or.inl ⟨hxa, Reachable.refl _⟩)
        · exact Or.inl hxb
      · rcases ih with hxb | ⟨hxa, _⟩ | ⟨hxb, _⟩
        · exact Or.inr (Or.inr ⟨hxb, Reachable.refl _⟩)
        · exact Or.inl hxa
        · exact Or.inr (Or.inr ⟨hxb, Reachable.refl _⟩)

/-- Fundamental Spanning-Tree Exchange Lemma:
    Given a spanning tree `T` of `G`, a non-tree edge `e = (a, b)` of `G`, and a tree edge
    `f = (c, d)` of `T` such that `a` and `b` lie in different components of `T \ {f}`,
    the swapped edge set `T' = (T \ {f}) ∪ {e}` is a spanning tree of `G` with
    `totalWeight G T' + G.weight c d = totalWeight G T + G.weight a b`. -/
theorem tree_exchange {n : Nat} {G : WGraph n} {T : EdgeSet n}
    (hT : IsSpanningTree G T) {a b c d : Fin n}
    (heG : G.adj a b = true) (heNotT : T a b = false) (hfT : T c d = true)
    (hsep : ¬ Reachable (removeEdge T c d) a b) :
    IsSpanningTree G (swapEdge T a b c d) ∧
    totalWeight G (swapEdge T a b c d) + G.weight c d = totalWeight G T + G.weight a b := by
  have hab_ne : a ≠ b := by
    intro h; subst h; rw [G.adj_irrefl] at heG; exact Bool.noConfusion heG
  have hTf_undir : IsUndirected (removeEdge T c d) := removeEdge_undirected hT.undirected
  have hT'_undir : IsUndirected (swapEdge T a b c d) := addEdge_undirected hTf_undir hab_ne
  have hT'_sub : IsSubgraph (swapEdge T a b c d) G := by
    intro u v huv
    simp only [swapEdge, addEdge, removeEdge, Bool.or_eq_true, Bool.and_eq_true] at huv
    rcases huv with ⟨hTuv, _⟩ | hsame
    · exact hT.subgraph u v hTuv
    · rw [sameEdge_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heG
      · rw [G.adj_symm]; exact heG
  -- Connectivity of T'
  have hT'_conn : IsConnected (swapEdge T a b c d) := by
    have hsub_Tf : EdgeSubset (removeEdge T c d) (swapEdge T a b c d) := by
      intro u v h; simp [swapEdge, addEdge, h]
    have hab_edge : swapEdge T a b c d a b = true := by
      have hs : sameEdge a b a b = true := by rw [sameEdge_iff]; exact Or.inl ⟨rfl, rfl⟩
      simp [swapEdge, addEdge, hs]
    have hba_edge : swapEdge T a b c d b a = true := by
      rw [hT'_undir.1]; exact hab_edge
    have hcd_T' : Reachable (swapEdge T a b c d) c d := by
      rcases reachable_removeEdge_dichotomy hT.connected c d a with hca | hda <;>
      rcases reachable_removeEdge_dichotomy hT.connected c d b with hcb | hdb
      · exact absurd (Reachable.trans (Reachable.symm hTf_undir.1 hca) hcb) hsep
      · exact Reachable.trans (Reachable.mono hsub_Tf hca)
          (Reachable.trans (Reachable.step (Reachable.refl a) hab_edge)
            (Reachable.symm hT'_undir.1 (Reachable.mono hsub_Tf hdb)))
      · exact Reachable.trans (Reachable.mono hsub_Tf hcb)
          (Reachable.trans (Reachable.step (Reachable.refl b) hba_edge)
            (Reachable.symm hT'_undir.1 (Reachable.mono hsub_Tf hda)))
      · exact absurd (Reachable.trans (Reachable.symm hTf_undir.1 hda) hdb) hsep
    have hdc_T' : Reachable (swapEdge T a b c d) d c := Reachable.symm hT'_undir.1 hcd_T'
    intro u v
    have hcu : Reachable (swapEdge T a b c d) c u := by
      rcases reachable_removeEdge_dichotomy hT.connected c d u with hcu | hdu
      · exact Reachable.mono hsub_Tf hcu
      · exact Reachable.trans hcd_T' (Reachable.mono hsub_Tf hdu)
    have hcv : Reachable (swapEdge T a b c d) c v := by
      rcases reachable_removeEdge_dichotomy hT.connected c d v with hcv | hdv
      · exact Reachable.mono hsub_Tf hcv
      · exact Reachable.trans hcd_T' (Reachable.mono hsub_Tf hdv)
    exact Reachable.trans (Reachable.symm hT'_undir.1 hcu) hcv
  -- Acyclicity (every edge of T' is a bridge)
  have hT'_acyc : ∀ x y : Fin n, swapEdge T a b c d x y = true →
      ¬ Reachable (removeEdge (swapEdge T a b c d) x y) x y := by
    intro x y hxy hreach
    by_cases hsame_ab : sameEdge x y a b = true
    · -- Edge (x, y) is {a, b}: removing it leaves T \ {c, d}
      have hsub_eq : EdgeSubset (removeEdge (swapEdge T a b c d) x y) (removeEdge T c d) := by
        intro u v huv
        simp only [removeEdge, swapEdge, addEdge, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at huv
        rcases huv with ⟨⟨hTuv, hncd⟩ | hsab, hnxy⟩
        · simp [removeEdge, hTuv, hncd]
        · exfalso
          rw [sameEdge_iff] at hsame_ab hsab
          have hxy_uv : sameEdge u v x y = true := by
            rw [sameEdge_iff]
            rcases hsame_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          rw [hxy_uv] at hnxy; exact Bool.noConfusion hnxy
      have hreach_Tf := Reachable.mono hsub_eq hreach
      rw [sameEdge_iff] at hsame_ab
      rcases hsame_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep hreach_Tf
      · exact hsep (Reachable.symm hTf_undir.1 hreach_Tf)
    · -- Edge (x, y) is an old edge of T \ {c, d}
      have hxy_Tf : removeEdge T c d x y = true := by
        simp only [swapEdge, addEdge, Bool.or_eq_true] at hxy
        rcases hxy with h | h
        · exact h
        · exact absurd h hsame_ab
      have hxy_T : T x y = true := by
        simp only [removeEdge, Bool.and_eq_true] at hxy_Tf
        exact hxy_Tf.1
      let E0 := removeEdge (removeEdge T c d) x y
      have hsub_add : EdgeSubset (removeEdge (swapEdge T a b c d) x y) (addEdge E0 a b) := by
        intro u v huv
        simp only [removeEdge, swapEdge, addEdge, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at huv
        simp only [addEdge, E0, removeEdge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        rcases huv with ⟨⟨hTuv, hncd⟩ | hsab, hnxy⟩
        · exact Or.inl ⟨⟨hTuv, hncd⟩, hnxy⟩
        · exact Or.inr hsab
      have hreach_add := Reachable.mono hsub_add hreach
      have hE0_sub_Tf : EdgeSubset E0 (removeEdge T c d) := by
        intro u v h
        simp only [E0, removeEdge, Bool.and_eq_true] at h
        simp [removeEdge, h.1.1, h.1.2]
      have hE0_sub_Txy : EdgeSubset E0 (removeEdge T x y) := by
        intro u v h
        simp only [E0, removeEdge, Bool.and_eq_true, Bool.not_eq_true'] at h
        simp [removeEdge, h.1.1, h.2]
      rcases reachable_addEdge_dichotomy hreach_add with hE0xy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
      · exact hT.acyclic x y hxy_T (Reachable.mono hE0_sub_Txy hE0xy)
      · -- a ⇝ x — y ⇝ b in T \ {c, d}
        have hax_Tf := Reachable.symm hTf_undir.1 (Reachable.mono hE0_sub_Tf hxa)
        have hyb_Tf := Reachable.symm hTf_undir.1 (Reachable.mono hE0_sub_Tf hby)
        exact hsep (Reachable.trans (Reachable.step hax_Tf hxy_Tf) hyb_Tf)
      · -- a ⇝ y — x ⇝ b in T \ {c, d}
        have hay_Tf := Reachable.mono hE0_sub_Tf hay
        have hxb_Tf := Reachable.mono hE0_sub_Tf hxb
        have hyx_Tf : removeEdge T c d y x = true := by rw [hTf_undir.1]; exact hxy_Tf
        exact hsep (Reachable.trans (Reachable.step hay_Tf hyx_Tf) hxb_Tf)
  -- Weight accounting
  have hnot_Tf : removeEdge T c d a b = false := by
    simp [removeEdge, heNotT]
  have hwt_add := totalWeight_addEdge G (removeEdge T c d) hTf_undir hab_ne hnot_Tf
  have hwt_rem := totalWeight_removeEdge G T hT.undirected hfT
  have hwt : totalWeight G (swapEdge T a b c d) + G.weight c d = totalWeight G T + G.weight a b := by
    change totalWeight G (addEdge (removeEdge T c d) a b) + G.weight c d =
      totalWeight G T + G.weight a b
    omega
  exact ⟨⟨hT'_undir, hT'_sub, hT'_conn, hT'_acyc⟩, hwt⟩

/-! ### Simple (`Nodup`) Paths and Separating Crossing Edges -/

/-- A simple path in `E` from `a` to `b` given as a `Nodup` vertex list. -/
inductive SimplePath {n : Nat} (E : EdgeSet n) : Fin n → Fin n → List (Fin n) → Prop where
  | single (u : Fin n) : SimplePath E u u [u]
  | cons {u v w : Fin n} {rest : List (Fin n)} :
      E u v = true → u ∉ rest → SimplePath E v w rest → SimplePath E u w (u :: rest)

private theorem simplePath_head_mem {n : Nat} {E : EdgeSet n} {a b : Fin n} {p : List (Fin n)}
    (hp : SimplePath E a b p) : a ∈ p := by
  cases hp <;> simp

private theorem simplePath_last_mem {n : Nat} {E : EdgeSet n} {a b : Fin n} {p : List (Fin n)}
    (hp : SimplePath E a b p) : b ∈ p := by
  induction hp with
  | single => simp
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem simplePath_reach {n : Nat} {E : EdgeSet n} {a b : Fin n} {p : List (Fin n)}
    (hp : SimplePath E a b p) : Reachable E a b := by
  induction hp with
  | single => exact Reachable.refl _
  | cons hedge _ _ ih => exact Reachable.trans (Reachable.step (Reachable.refl _) hedge) ih

/-- Take suffix of a simple path starting from any vertex `x ∈ p`. -/
private theorem simplePath_suffix {n : Nat} {E : EdgeSet n} {a b x : Fin n} {p : List (Fin n)}
    (hp : SimplePath E a b p) (hx : x ∈ p) : ∃ q : List (Fin n), SimplePath E x b q := by
  induction hp with
  | single =>
    simp at hx
    subst hx
    exact ⟨[x], SimplePath.single x⟩
  | cons hedge hnotin hp' ih =>
    simp at hx
    rcases hx with rfl | hx'
    · exact ⟨_, SimplePath.cons hedge hnotin hp'⟩
    · exact ih hx'

/-- Every reachable pair in an undirected edge set is connected by a simple path. -/
theorem exists_simplePath {n : Nat} {E : EdgeSet n} (hsymm : ∀ u v, E u v = E v u)
    {a b : Fin n} (h : Reachable E a b) : ∃ p : List (Fin n), SimplePath E a b p := by
  have hrev := Reachable.symm hsymm h
  clear h
  induction hrev with
  | refl => exact ⟨[b], SimplePath.single b⟩
  | step hprev hedge ih =>
    rename_i u v
    rcases ih with ⟨p, hp⟩
    by_cases hmem : v ∈ p
    · exact simplePath_suffix hp hmem
    · have hedge' : E v u = true := by rw [hsymm]; exact hedge
      exact ⟨v :: p, SimplePath.cons hedge' hmem hp⟩

/-- Every edge on a simple path in `E` avoids `x` on the remainder of the path, so if `p`
    is a simple path from `a` to `b` in a tree `T`, then EVERY edge `(c, d)` on `p`
    separates `a` and `b` in `T \ {c, d}`! -/
private theorem simplePath_avoid_edge {n : Nat} {E : EdgeSet n} {a b c d : Fin n}
    {p : List (Fin n)} (hp : SimplePath E a b p) (hc : c ∉ p) :
    Reachable (removeEdge E c d) a b := by
  induction hp with
  | single => exact Reachable.refl _
  | @cons u v _ rest hedge _ _ ih =>
    have huc : u ≠ c := fun h => hc (by simp [h])
    have hcr : c ∉ rest := fun h => hc (List.mem_cons_of_mem _ h)
    have hvc : v ≠ c := fun h => hcr (by rw [← h]; exact simplePath_head_mem ‹_›)
    have hsame : sameEdge u v c d = false := by
      cases hs : sameEdge u v c d
      · rfl
      · rw [sameEdge_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 huc
        · exact absurd h2 hvc
    have hedge' : removeEdge E c d u v = true := by simp [removeEdge, hedge, hsame]
    exact Reachable.trans (Reachable.step (Reachable.refl _) hedge') (ih hcr)

/-- Along any simple path from `a` to `b` in a spanning tree `T` with `S a ≠ S b`,
    there is an edge `(c, d)` of `T` crossing `S` (`S c ≠ S d`) that separates `a` and `b`
    in `T \ {c, d}`. -/
theorem exists_separating_crossing_edge {n : Nat} {G : WGraph n} {T : EdgeSet n}
    (hT : IsSpanningTree G T) (S : Fin n → Bool) {a b : Fin n} (hcross : S a ≠ S b) :
    ∃ c d : Fin n, T c d = true ∧ S c ≠ S d ∧ ¬ Reachable (removeEdge T c d) a b := by
  rcases exists_simplePath hT.undirected.1 (hT.connected a b) with ⟨p, hp⟩
  have haux : ∀ {x y : Fin n} {q : List (Fin n)},
      SimplePath T x y q → S x ≠ S y →
      ∃ c d : Fin n, T c d = true ∧ S c ≠ S d ∧ c ∈ q ∧ d ∈ q ∧
        Reachable (removeEdge T c d) x c ∧ Reachable (removeEdge T c d) d y := by
    intro x y q hq
    induction hq with
    | single u =>
      intro hne; exact absurd rfl hne
    | @cons u v w rest hedge hnotin hrest ih =>
      intro hne
      by_cases huv : S u = S v
      · have hvw : S v ≠ S w := by rw [← huv]; exact hne
        rcases ih hvw with ⟨c, d, hTcd, hScd, hc_mem, hd_mem, hvc, hdw⟩
        have huc : u ≠ c := fun h => hnotin (h ▸ hc_mem)
        have hud : u ≠ d := fun h => hnotin (h ▸ hd_mem)
        have hsame : sameEdge u v c d = false := by
          cases hs : sameEdge u v c d
          · rfl
          · rw [sameEdge_iff] at hs
            rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 huc
            · exact absurd h1 hud
        have huv_rem : removeEdge T c d u v = true := by simp [removeEdge, hedge, hsame]
        exact ⟨c, d, hTcd, hScd, List.mem_cons_of_mem _ hc_mem, List.mem_cons_of_mem _ hd_mem,
               Reachable.trans (Reachable.step (Reachable.refl u) huv_rem) hvc, hdw⟩
      · exact ⟨u, v, hedge, huv, List.mem_cons_self, List.mem_cons_of_mem _ (simplePath_head_mem hrest),
               Reachable.refl u, simplePath_avoid_edge hrest hnotin⟩
  rcases haux hp hcross with ⟨c, d, hTcd, hScd, _, _, hac, hdb⟩
  refine ⟨c, d, hTcd, hScd, ?_⟩
  intro hab
  have hTf_undir : IsUndirected (removeEdge T c d) := removeEdge_undirected hT.undirected
  have hca := Reachable.symm hTf_undir.1 hac
  have hbd := Reachable.symm hTf_undir.1 hdb
  exact hT.acyclic c d hTcd (Reachable.trans hca (Reachable.trans hab hbd))

/-! ### Main MST Theorems: Cut Property, Cycle Property & Safe-Edge Soundness -/

/-- Cut Property (Existence):
    Let `S` be any cut of `G`, and let `e = (a, b)` be a minimum-weight edge of `G` crossing `S`.
    If `G` admits an MST, then `e` belongs to some MST of `G`. -/
theorem cut_property_exists {n : Nat} {G : WGraph n} (S : Fin n → Bool) {a b : Fin n}
    (heG : G.adj a b = true) (hcross : S a ≠ S b)
    (hmin : ∀ u v : Fin n, G.adj u v = true → S u ≠ S v → G.weight a b ≤ G.weight u v)
    (hexMST : ∃ T : EdgeSet n, IsMST G T) :
    ∃ T' : EdgeSet n, IsMST G T' ∧ T' a b = true := by
  rcases hexMST with ⟨T, hT_st, hT_min⟩
  by_cases heT : T a b = true
  · exact ⟨T, ⟨hT_st, hT_min⟩, heT⟩
  · have heNotT : T a b = false := by
      cases h : T a b
      · rfl
      · exact absurd h heT
    rcases exists_separating_crossing_edge hT_st S hcross with ⟨c, d, hfT, hfCross, hsep⟩
    rcases tree_exchange hT_st heG heNotT hfT hsep with ⟨hT'_st, hwt⟩
    have hle_wt : G.weight a b ≤ G.weight c d := hmin c d (hT_st.subgraph c d hfT) hfCross
    have hT'_le : totalWeight G (swapEdge T a b c d) ≤ totalWeight G T := by omega
    have hT'_mst : IsMST G (swapEdge T a b c d) :=
      ⟨hT'_st, fun T'' hT'' => Nat.le_trans hT'_le (hT_min T'' hT'')⟩
    have heT' : swapEdge T a b c d a b = true := by
      have hs : sameEdge a b a b = true := by rw [sameEdge_iff]; exact Or.inl ⟨rfl, rfl⟩
      simp [swapEdge, addEdge, hs]
    exact ⟨swapEdge T a b c d, hT'_mst, heT'⟩

/-- Cut Property (Uniqueness):
    If `e = (a, b)` is the strictly lightest edge of `G` crossing cut `S`,
    then `e` belongs to EVERY MST of `G`. -/
theorem cut_property_unique {n : Nat} {G : WGraph n} (S : Fin n → Bool) {a b : Fin n}
    (heG : G.adj a b = true) (hcross : S a ≠ S b)
    (hstrict : ∀ u v : Fin n, G.adj u v = true → S u ≠ S v →
      sameEdge u v a b = false → G.weight a b < G.weight u v)
    {T : EdgeSet n} (hMST : IsMST G T) :
    T a b = true := by
  rcases hMST with ⟨hT_st, hT_min⟩
  cases heT : T a b
  · exfalso
    rcases exists_separating_crossing_edge hT_st S hcross with ⟨c, d, hfT, hfCross, hsep⟩
    have hneq_ef : sameEdge c d a b = false := by
      cases hs : sameEdge c d a b
      · rfl
      · rw [sameEdge_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [heT] at hfT; exact Bool.noConfusion hfT
        · rw [hT_st.undirected.1, heT] at hfT; exact Bool.noConfusion hfT
    rcases tree_exchange hT_st heG heT hfT hsep with ⟨hT'_st, hwt⟩
    have hlt_wt : G.weight a b < G.weight c d := hstrict c d (hT_st.subgraph c d hfT) hfCross hneq_ef
    have hle_T := hT_min (swapEdge T a b c d) hT'_st
    omega
  · rfl

/-- A cycle path witness in `G`: a path in `G` from `a` to `b` whose edges are all
    strictly lighter than `G.weight a b` (representing the complement of edge `{a, b}` in a cycle). -/
inductive LighterPath {n : Nat} (G : WGraph n) (bound : Nat) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : LighterPath G bound u u
  | step {u v w : Fin n} :
      LighterPath G bound u v → G.adj v w = true → G.weight v w < bound →
      LighterPath G bound u w

/-- Cycle Property:
    If edge `e = (a, b)` of `G` closes a cycle whose other edges are all strictly lighter than
    `G.weight a b` (i.e., `LighterPath G (G.weight a b) a b`), then `e` belongs to NO MST of `G`. -/
theorem cycle_property {n : Nat} {G : WGraph n} {a b : Fin n}
    (hpath : LighterPath G (G.weight a b) a b)
    {T : EdgeSet n} (hMST : IsMST G T) :
    T a b = false := by
  rcases hMST with ⟨hT_st, hT_min⟩
  cases heT : T a b
  · rfl
  · exfalso
    have hnot_ab : ¬ Reachable (removeEdge T a b) a b := hT_st.acyclic a b heT
    have hcross_edge : ∀ {x y : Fin n},
        LighterPath G (G.weight a b) x y →
        Reachable (removeEdge T a b) a x → ¬ Reachable (removeEdge T a b) a y →
        ∃ c d : Fin n, G.adj c d = true ∧ G.weight c d < G.weight a b ∧
          Reachable (removeEdge T a b) a c ∧ ¬ Reachable (removeEdge T a b) a d := by
      intro x y hp
      induction hp with
      | refl => intro h1 h2; exact absurd h1 h2
      | step hprev hedge hlt ih =>
        rename_i u v
        intro hx hny
        by_cases hu : Reachable (removeEdge T a b) a u
        · exact ⟨u, v, hedge, hlt, hu, hny⟩
        · exact ih hx hu
    rcases hcross_edge hpath (Reachable.refl a) hnot_ab with ⟨c, d, hcdG, hlt_wt, hac, hnad⟩
    have hsep_cd : ¬ Reachable (removeEdge T a b) c d := by
      intro hcd_reach
      exact hnad (Reachable.trans hac hcd_reach)
    have hcd_notT : T c d = false := by
      cases h : T c d
      · rfl
      · exfalso
        have hsame : sameEdge c d a b = true := by
          cases hs : sameEdge c d a b
          · exfalso
            have hrem : removeEdge T a b c d = true := by simp [removeEdge, h, hs]
            exact hsep_cd (Reachable.step (Reachable.refl c) hrem)
          · rfl
        rw [sameEdge_iff] at hsame
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Nat.lt_irrefl _ hlt_wt
        · rw [G.weight_symm] at hlt_wt; exact Nat.lt_irrefl _ hlt_wt
    rcases tree_exchange hT_st hcdG hcd_notT heT hsep_cd with ⟨hT'_st, hwt⟩
    have hle_T := hT_min (swapEdge T c d a b) hT'_st
    omega

/-- Greedy Safe-Edge Soundness (Unifying Kruskal's & Prim's Algorithms):
    If `A` is a subset of some MST `T` of `G`, `S` is a cut that `A` respects (no edge of `A`
    crosses `S`), and `e = (a, b)` is a minimum-weight edge of `G` crossing `S`, then
    `addEdge A a b` is a subset of some MST `T'` of `G`. -/
theorem safe_edge_of_min_cut {n : Nat} {G : WGraph n} {A : EdgeSet n}
    (S : Fin n → Bool) {a b : Fin n}
    (hA_mst : ∃ T : EdgeSet n, IsMST G T ∧ EdgeSubset A T)
    (hrespect : ∀ u v : Fin n, A u v = true → S u = S v)
    (heG : G.adj a b = true) (hcross : S a ≠ S b)
    (hmin : ∀ u v : Fin n, G.adj u v = true → S u ≠ S v → G.weight a b ≤ G.weight u v) :
    ∃ T' : EdgeSet n, IsMST G T' ∧ EdgeSubset (addEdge A a b) T' := by
  rcases hA_mst with ⟨T, ⟨hT_st, hT_min⟩, hA_sub⟩
  by_cases heT : T a b = true
  · refine ⟨T, ⟨hT_st, hT_min⟩, ?_⟩
    intro u v huv
    simp only [addEdge, Bool.or_eq_true] at huv
    rcases huv with hA | hs
    · exact hA_sub u v hA
    · rw [sameEdge_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heT
      · rw [hT_st.undirected.1]; exact heT
  · have heNotT : T a b = false := by
      cases h : T a b
      · rfl
      · exact absurd h heT
    rcases exists_separating_crossing_edge hT_st S hcross with ⟨c, d, hfT, hfCross, hsep⟩
    rcases tree_exchange hT_st heG heNotT hfT hsep with ⟨hT'_st, hwt⟩
    have hle_wt : G.weight a b ≤ G.weight c d := hmin c d (hT_st.subgraph c d hfT) hfCross
    have hT'_le : totalWeight G (swapEdge T a b c d) ≤ totalWeight G T := by omega
    have hT'_mst : IsMST G (swapEdge T a b c d) :=
      ⟨hT'_st, fun T'' hT'' => Nat.le_trans hT'_le (hT_min T'' hT'')⟩
    refine ⟨swapEdge T a b c d, hT'_mst, ?_⟩
    intro u v huv
    simp only [addEdge, Bool.or_eq_true] at huv
    simp only [swapEdge, addEdge, removeEdge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rcases huv with hA | hs
    · left
      refine ⟨hA_sub u v hA, ?_⟩
      cases hscd : sameEdge u v c d
      · rfl
      · exfalso
        have hSuv := hrespect u v hA
        rw [sameEdge_iff] at hscd
        rcases hscd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfCross hSuv
        · exact hfCross hSuv.symm
    · exact Or.inr hs

#print axioms tree_exchange
#print axioms cut_property_exists
#print axioms cut_property_unique
#print axioms cycle_property
#print axioms safe_edge_of_min_cut

end Algorithms.MSTCutCycle
