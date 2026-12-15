/-
  Theorem 58: Kruskal's MST Algorithm — End-to-End Correctness & Optimality
  (Kruskal 1956)

  Formalizes weighted undirected graphs on `Fin n` as edge lists `(u, v, w)`,
  reachability, forests (acyclic edge lists), spanning trees, insertion sort
  by edge weight, and Kruskal's greedy algorithm.

  Main results:
  1. `kruskal_isForest`: `kruskal G` is always an acyclic forest.
  2. `kruskal_reach_iff`: `kruskal G` has the exact same reachability relation as `G`.
  3. `kruskal_isSpanningTree`: If `G` is connected, `kruskal G` is a spanning tree of `G`.
  4. `kruskal_optimal`: If `G` is connected, `totalWeight (kruskal G) ≤ totalWeight T`
     for EVERY spanning tree `T` of `G`.

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.KruskalMSTAlgorithm

/-- A weighted undirected edge on `Fin n`. -/
structure Edge (n : Nat) where
  u : Fin n
  v : Fin n
  w : Int
deriving DecidableEq

/-- Undirected endpoint incidence for an edge. -/
def Edge.connects {n : Nat} (e : Edge n) (a b : Fin n) : Prop :=
  (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)

theorem Edge.connects_symm {n : Nat} {e : Edge n} {a b : Fin n}
    (h : e.connects a b) : e.connects b a := by
  cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

/-- Undirected reachability in an edge list `F`. -/
inductive Reach {n : Nat} (F : List (Edge n)) : Fin n → Fin n → Prop where
  | refl (a : Fin n) : Reach F a a
  | step {a b c : Fin n} {e : Edge n} :
      e ∈ F → e.connects a b → Reach F b c → Reach F a c

theorem Reach.trans {n : Nat} {F : List (Edge n)} {a b c : Fin n}
    (h1 : Reach F a b) (h2 : Reach F b c) : Reach F a c := by
  induction h1 with
  | refl => exact h2
  | step hm hc _ ih => exact Reach.step hm hc (ih h2)

theorem Reach.symm {n : Nat} {F : List (Edge n)} {a b : Fin n}
    (h : Reach F a b) : Reach F b a := by
  induction h with
  | refl => exact Reach.refl _
  | step hm hc _ ih =>
    exact Reach.trans ih (Reach.step hm (Edge.connects_symm hc) (Reach.refl _))

theorem Reach.mono {n : Nat} {F₁ F₂ : List (Edge n)}
    (hsub : ∀ e, e ∈ F₁ → e ∈ F₂) {a b : Fin n} (h : Reach F₁ a b) : Reach F₂ a b := by
  induction h with
  | refl => exact Reach.refl _
  | step hm hc _ ih => exact Reach.step (hsub _ hm) hc ih

theorem Reach.of_edge {n : Nat} {F : List (Edge n)} {e : Edge n} (he : e ∈ F) :
    Reach F e.u e.v :=
  Reach.step he (Or.inl ⟨rfl, rfl⟩) (Reach.refl _)

/-- Fundamental single-edge decomposition of reachability in `e :: L`. -/
theorem reach_cons_iff {n : Nat} {e : Edge n} {L : List (Edge n)} {x y : Fin n} :
    Reach (e :: L) x y ↔
      Reach L x y ∨
      (Reach L x e.u ∧ Reach L e.v y) ∨
      (Reach L x e.v ∧ Reach L e.u y) := by
  constructor
  · intro h
    induction h with
    | refl a => exact Or.inl (Reach.refl a)
    | @step a b c f hf hconn _ ih =>
      rcases List.mem_cons.mp hf with rfl | hfL
      · -- Used edge `e`
        rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨Reach.refl _, hL⟩)
          · exact Or.inr (Or.inl ⟨Reach.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨Reach.refl _, hL⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨Reach.refl _, h2⟩)
      · -- Used edge `f ∈ L`
        have hab : Reach L a b := Reach.step hfL hconn (Reach.refl _)
        rcases ih with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Reach.trans hab hL)
        · exact Or.inr (Or.inl ⟨Reach.trans hab h1, h2⟩)
        · exact Or.inr (Or.inr ⟨Reach.trans hab h1, h2⟩)
  · intro h
    have hsub : ∀ f, f ∈ L → f ∈ e :: L := fun _ hf => List.mem_cons_of_mem e hf
    rcases h with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Reach.mono hsub hL
    · exact Reach.trans (Reach.mono hsub h1)
        (Reach.trans (Reach.of_edge (List.mem_cons_self ..)) (Reach.mono hsub h2))
    · exact Reach.trans (Reach.mono hsub h1)
        (Reach.trans (Reach.symm (Reach.of_edge (List.mem_cons_self ..))) (Reach.mono hsub h2))

/-- Total weight of an edge list. -/
def totalWeight {n : Nat} : List (Edge n) → Int
  | [] => 0
  | e :: rest => e.w + totalWeight rest

theorem totalWeight_append {n : Nat} (A B : List (Edge n)) :
    totalWeight (A ++ B) = totalWeight A + totalWeight B := by
  induction A with
  | nil => simp [totalWeight]
  | cons e A ih => simp [totalWeight, ih]; omega

/-- An edge list is an acyclic forest if each edge connects previously disconnected vertices. -/
inductive IsForest {n : Nat} : List (Edge n) → Prop where
  | nil : IsForest []
  | cons {e : Edge n} {F : List (Edge n)} :
      IsForest F → ¬ Reach F e.u e.v → IsForest (e :: F)

/-- Every edge in a forest is unique (`Nodup`). -/
theorem IsForest.nodup {n : Nat} {F : List (Edge n)} (hF : IsForest F) : F.Nodup := by
  induction hF with
  | nil => exact List.nodup_nil
  | @cons e F _ hne ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    exact hne (Reach.of_edge hmem)

/-- Removing any edge from a forest leaves a forest, and disconnects that edge's endpoints. -/
theorem IsForest.split_disconnects {n : Nat} {F : List (Edge n)} (hF : IsForest F) :
    ∀ {A B : List (Edge n)} {f : Edge n}, F = A ++ f :: B →
      IsForest (A ++ B) ∧ ¬ Reach (A ++ B) f.u f.v := by
  induction hF with
  | nil =>
    intro A B f heq
    cases A <;> simp at heq
  | @cons e F hF hne ih =>
    intro A B f heq
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨hF, hne⟩
    | cons a A' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hF_eq⟩
      rcases ih hF_eq with ⟨hF_ab, hdis_f⟩
      have hsub_ab : ∀ x, x ∈ A' ++ B → x ∈ F := by
        intro x hx
        rw [hF_eq]
        rcases List.mem_append.mp hx with hA | hB
        · exact List.mem_append_left _ hA
        · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
      have hne_ab : ¬ Reach (A' ++ B) e.u e.v := fun h => hne (Reach.mono hsub_ab h)
      refine ⟨IsForest.cons hF_ab hne_ab, ?_⟩
      intro hreach
      rcases reach_cons_iff.mp hreach with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdis_f hL
      · -- `f.u -> e.u` and `e.v -> f.v` in `A' ++ B`, so `e.u -> f.u -> f.v -> e.v` in `F`
        have hfF : f ∈ F := by rw [hF_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have h_eu_ev : Reach F e.u e.v :=
          Reach.trans (Reach.symm (Reach.mono hsub_ab h1))
            (Reach.trans (Reach.of_edge hfF) (Reach.symm (Reach.mono hsub_ab h2)))
        exact hne h_eu_ev
      · -- `f.u -> e.v` and `e.u -> f.v` in `A' ++ B`, so `e.u -> f.v -> f.u -> e.v` in `F`
        have hfF : f ∈ F := by rw [hF_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have h_eu_ev : Reach F e.u e.v :=
          Reach.trans (Reach.mono hsub_ab h2)
            (Reach.trans (Reach.symm (Reach.of_edge hfF)) (Reach.mono hsub_ab h1))
        exact hne h_eu_ev

/-- A cut predicate `S` is crossed by edge `f`. -/
def CrossesCut {n : Nat} (S : Fin n → Prop) (f : Edge n) : Prop :=
  (S f.u ∧ ¬ S f.v) ∨ (S f.v ∧ ¬ S f.u)

/--
  **Forest Cut-Exchange Existence Lemma:**
  If `T` is a forest in which `x` reaches `y`, and cut `S` separates `x` from `y`
  (`S x` and `¬ S y`), then there exists a split `T = A ++ f :: B` such that `f`
  crosses `S` and removing `f` disconnects `x` from `y` (`¬ Reach (A ++ B) x y`).
-/
theorem forest_cut_edge_exists {n : Nat} {T : List (Edge n)} (hT : IsForest T)
    (S : Fin n → Prop) :
    ∀ {x y : Fin n}, Reach T x y → S x → ¬ S y →
      ∃ A f B, T = A ++ f :: B ∧ CrossesCut S f ∧ ¬ Reach (A ++ B) x y := by
  induction hT with
  | nil =>
    intro x y hxy hSx hSy
    cases hxy with
    | refl => exact False.elim (hSy hSx)
    | step hm => cases hm
  | @cons g T' hT' hg_ne ih =>
    intro x y hxy hSx hSy
    by_cases hT'_xy : Reach T' x y
    · rcases ih hT'_xy hSx hSy with ⟨A', f, B', hT'_eq, hcross, hdis⟩
      refine ⟨g :: A', f, B', by simp [hT'_eq], hcross, ?_⟩
      intro hreach
      rcases reach_cons_iff.mp hreach with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdis hL
      · -- `x -> g.u` and `g.v -> y` in `A' ++ B'`, while `x -> y` in `T' = A' ++ f :: B'`
        have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
          intro e he; rw [hT'_eq]
          rcases List.mem_append.mp he with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
        have h_gu_gv : Reach T' g.u g.v :=
          Reach.trans (Reach.symm (Reach.mono hsub h1))
            (Reach.trans hT'_xy (Reach.symm (Reach.mono hsub h2)))
        exact hg_ne h_gu_gv
      · have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
          intro e he; rw [hT'_eq]
          rcases List.mem_append.mp he with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
        have h_gu_gv : Reach T' g.u g.v :=
          Reach.trans (Reach.mono hsub h2)
            (Reach.trans (Reach.symm hT'_xy) (Reach.mono hsub h1))
        exact hg_ne h_gu_gv
    · -- `g` is essential for `Reach (g :: T') x y`
      rcases reach_cons_iff.mp hxy with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact False.elim (hT'_xy hL)
      · -- `Reach T' x g.u` and `Reach T' g.v y`
        by_cases hSgu : S g.u
        · by_cases hSgv : S g.v
          · -- `S g.v` and `¬ S y`: apply IH to `(g.v, y)`
            rcases ih h2 hSgv hSy with ⟨A', f, B', hT'_eq, hcross, hdis⟩
            refine ⟨g :: A', f, B', by simp [hT'_eq], hcross, ?_⟩
            intro hreach
            have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
              intro e he; rw [hT'_eq]
              rcases List.mem_append.mp he with hA | hB
              · exact List.mem_append_left _ hA
              · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
            rcases reach_cons_iff.mp hreach with hL | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hT'_xy (Reach.mono hsub hL)
            · exact hdis hb
            · exact hg_ne (Reach.trans (Reach.symm h1) (Reach.mono hsub ha))
          · -- `S g.u` and `¬ S g.v`: `g` itself crosses `S`!
            exact ⟨[], g, T', rfl, Or.inl ⟨hSgu, hSgv⟩, hT'_xy⟩
        · -- `S x` and `¬ S g.u`: apply IH to `(x, g.u)`
          rcases ih h1 hSx hSgu with ⟨A', f, B', hT'_eq, hcross, hdis⟩
          refine ⟨g :: A', f, B', by simp [hT'_eq], hcross, ?_⟩
          intro hreach
          have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
            intro e he; rw [hT'_eq]
            rcases List.mem_append.mp he with hA | hB
            · exact List.mem_append_left _ hA
            · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
          rcases reach_cons_iff.mp hreach with hL | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hT'_xy (Reach.mono hsub hL)
          · exact hdis ha
          · exact hg_ne (Reach.trans (Reach.symm h1) (Reach.mono hsub ha))
      · -- `Reach T' x g.v` and `Reach T' g.u y`
        by_cases hSgv : S g.v
        · by_cases hSgu : S g.u
          · -- `S g.u` and `¬ S y`: apply IH to `(g.u, y)`
            rcases ih h2 hSgu hSy with ⟨A', f, B', hT'_eq, hcross, hdis⟩
            refine ⟨g :: A', f, B', by simp [hT'_eq], hcross, ?_⟩
            intro hreach
            have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
              intro e he; rw [hT'_eq]
              rcases List.mem_append.mp he with hA | hB
              · exact List.mem_append_left _ hA
              · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
            rcases reach_cons_iff.mp hreach with hL | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hT'_xy (Reach.mono hsub hL)
            · exact hg_ne (Reach.trans (Reach.symm (Reach.mono hsub ha)) h1)
            · exact hdis hb
          · -- `S g.v` and `¬ S g.u`: `g` itself crosses `S`!
            exact ⟨[], g, T', rfl, Or.inr ⟨hSgv, hSgu⟩, hT'_xy⟩
        · -- `S x` and `¬ S g.v`: apply IH to `(x, g.v)`
          rcases ih h1 hSx hSgv with ⟨A', f, B', hT'_eq, hcross, hdis⟩
          refine ⟨g :: A', f, B', by simp [hT'_eq], hcross, ?_⟩
          intro hreach
          have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
            intro e he; rw [hT'_eq]
            rcases List.mem_append.mp he with hA | hB
            · exact List.mem_append_left _ hA
            · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
          rcases reach_cons_iff.mp hreach with hL | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hT'_xy (Reach.mono hsub hL)
          · exact hg_ne (Reach.trans (Reach.symm (Reach.mono hsub ha)) h1)
          · exact hdis ha

/-- A graph `G` is connected if every pair of vertices is mutually reachable. -/
def IsConnected {n : Nat} (G : List (Edge n)) : Prop :=
  ∀ x y : Fin n, Reach G x y

/-- `T` is a spanning tree of `G`: subgraph of `G`, acyclic forest, and connected. -/
def IsSpanningTree {n : Nat} (G T : List (Edge n)) : Prop :=
  (∀ e, e ∈ T → e ∈ G) ∧ IsForest T ∧ IsConnected T

/--
  **Spanning Tree Exchange Lemma:**
  If `T = A ++ f :: B` is a spanning tree of `G`, `e ∈ G`, and removing `f`
  disconnects `e.u` from `e.v`, then `e :: (A ++ B)` is also a spanning tree of `G`
  with `totalWeight (e :: (A ++ B)) = totalWeight T - f.w + e.w`.
-/
theorem spanningTree_exchange {n : Nat} {G A B : List (Edge n)} {e f : Edge n}
    (hT : IsSpanningTree G (A ++ f :: B))
    (heG : e ∈ G)
    (hdis : ¬ Reach (A ++ B) e.u e.v) :
    IsSpanningTree G (e :: (A ++ B)) ∧
    totalWeight (e :: (A ++ B)) + f.w = totalWeight (A ++ f :: B) + e.w := by
  rcases hT with ⟨hsubG, hFor, hConn⟩
  rcases hFor.split_disconnects rfl with ⟨hFor_ab, _⟩
  have hsubG' : ∀ x, x ∈ e :: (A ++ B) → x ∈ G := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx_ab
    · exact heG
    · rcases List.mem_append.mp hx_ab with hA | hB
      · exact hsubG x (List.mem_append_left _ hA)
      · exact hsubG x (List.mem_append_right _ (List.mem_cons_of_mem f hB))
  have hFor' : IsForest (e :: (A ++ B)) := IsForest.cons hFor_ab hdis
  -- Show `f.u` reaches `f.v` in `e :: (A ++ B)`
  have hf_reach_T : Reach (f :: (A ++ B)) e.u e.v := by
    refine Reach.mono ?_ (hConn e.u e.v)
    intro x hx
    rcases List.mem_append.mp hx with hA | hB
    · exact List.mem_cons_of_mem f (List.mem_append_left _ hA)
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem f (List.mem_append_right _ hB')
  have hsub_ab_e : ∀ x, x ∈ A ++ B → x ∈ e :: (A ++ B) := fun _ hx => List.mem_cons_of_mem e hx
  have hf_in_new : Reach (e :: (A ++ B)) f.u f.v := by
    rcases reach_cons_iff.mp hf_reach_T with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (hdis hL)
    · exact Reach.trans (Reach.symm (Reach.mono hsub_ab_e h1))
        (Reach.trans (Reach.of_edge (List.mem_cons_self ..)) (Reach.symm (Reach.mono hsub_ab_e h2)))
    · exact Reach.trans (Reach.mono hsub_ab_e h2)
        (Reach.trans (Reach.symm (Reach.of_edge (List.mem_cons_self ..))) (Reach.mono hsub_ab_e h1))
  have hConn' : IsConnected (e :: (A ++ B)) := by
    intro x y
    have hxy := hConn x y
    induction hxy with
    | refl a => exact Reach.refl a
    | @step a b c g hg hconn _ ih =>
      have hab : Reach (e :: (A ++ B)) a b := by
        rcases List.mem_append.mp hg with hA | hB
        · exact Reach.step (List.mem_cons_of_mem e (List.mem_append_left _ hA)) hconn (Reach.refl _)
        · rcases List.mem_cons.mp hB with rfl | hB'
          · rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hf_in_new
            · exact Reach.symm hf_in_new
          · exact Reach.step (List.mem_cons_of_mem e (List.mem_append_right _ hB')) hconn (Reach.refl _)
      exact Reach.trans hab ih
  refine ⟨⟨hsubG', hFor', hConn'⟩, ?_⟩
  simp only [totalWeight, totalWeight_append]
  omega

/-! ### Insertion Sort by Edge Weight -/

/-- Insert an edge into a weight-sorted edge list. -/
def insertEdge {n : Nat} (e : Edge n) : List (Edge n) → List (Edge n)
  | [] => [e]
  | x :: xs => if e.w ≤ x.w then e :: x :: xs else x :: insertEdge e xs

/-- Sort an edge list in non-decreasing order of weight. -/
def sortEdges {n : Nat} : List (Edge n) → List (Edge n)
  | [] => []
  | e :: es => insertEdge e (sortEdges es)

/-- Non-decreasing weight order predicate. -/
inductive SortedByWeight {n : Nat} : List (Edge n) → Prop where
  | nil : SortedByWeight []
  | cons {e : Edge n} {es : List (Edge n)} :
      (∀ x, x ∈ es → e.w ≤ x.w) → SortedByWeight es → SortedByWeight (e :: es)

theorem mem_insertEdge {n : Nat} (e y : Edge n) (L : List (Edge n)) :
    y ∈ insertEdge e L ↔ y = e ∨ y ∈ L := by
  induction L with
  | nil => simp [insertEdge]
  | cons x xs ih =>
    simp only [insertEdge]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortEdges {n : Nat} (y : Edge n) (G : List (Edge n)) :
    y ∈ sortEdges G ↔ y ∈ G := by
  induction G with
  | nil => simp [sortEdges]
  | cons e es ih =>
    simp only [sortEdges, mem_insertEdge, List.mem_cons, ih]

theorem sortedByWeight_insertEdge {n : Nat} (e : Edge n) {L : List (Edge n)}
    (hL : SortedByWeight L) : SortedByWeight (insertEdge e L) := by
  induction hL with
  | nil => exact SortedByWeight.cons (fun _ h => by cases h) SortedByWeight.nil
  | @cons x xs hle hxs ih =>
    simp only [insertEdge]
    split
    · rename_i hex
      refine SortedByWeight.cons ?_ (SortedByWeight.cons hle hxs)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hex
      · exact Int.le_trans hex (hle y hy')
    · rename_i hgt
      refine SortedByWeight.cons ?_ ih
      intro y hy
      rcases (mem_insertEdge e y xs).mp hy with rfl | hy'
      · omega
      · exact hle y hy'

theorem sortedByWeight_sortEdges {n : Nat} (G : List (Edge n)) :
    SortedByWeight (sortEdges G) := by
  induction G with
  | nil => exact SortedByWeight.nil
  | cons e es ih => exact sortedByWeight_insertEdge e ih

/-! ### Kruskal's Algorithm -/

section Kruskal
open Classical

/--
  Kruskal's greedy loop: scans edges `rest` in non-decreasing weight order,
  adding each edge `e` to forest `F` iff `e.u` and `e.v` are not yet reachable in `F`.
-/
noncomputable def kruskalLoop {n : Nat} : List (Edge n) → List (Edge n) → List (Edge n)
  | [], F => F
  | e :: rest, F =>
    if Reach F e.u e.v then
      kruskalLoop rest F
    else
      kruskalLoop rest (e :: F)

/-- Kruskal's MST algorithm on edge list `G`. -/
noncomputable def kruskal {n : Nat} (G : List (Edge n)) : List (Edge n) :=
  kruskalLoop (sortEdges G) []

theorem kruskalLoop_subset {n : Nat} (rest F : List (Edge n)) :
    ∀ e, e ∈ kruskalLoop rest F → e ∈ rest ∨ e ∈ F := by
  induction rest generalizing F with
  | nil => intro e he; exact Or.inr he
  | cons x xs ih =>
    intro e he
    simp only [kruskalLoop] at he
    split at he
    · rcases ih F e he with hxs | hF
      · exact Or.inl (List.mem_cons_of_mem x hxs)
      · exact Or.inr hF
    · rcases ih (x :: F) e he with hxs | hF
      · exact Or.inl (List.mem_cons_of_mem x hxs)
      · rcases List.mem_cons.mp hF with rfl | hF'
        · exact Or.inl (List.mem_cons_self ..)
        · exact Or.inr hF'

theorem kruskalLoop_preserves_mem {n : Nat} (rest F : List (Edge n)) :
    ∀ e, e ∈ F → e ∈ kruskalLoop rest F := by
  induction rest generalizing F with
  | nil => intro e he; exact he
  | cons x xs ih =>
    intro e he
    simp only [kruskalLoop]
    split
    · exact ih F e he
    · exact ih (x :: F) e (List.mem_cons_of_mem x he)

theorem kruskalLoop_isForest {n : Nat} (rest F : List (Edge n)) (hF : IsForest F) :
    IsForest (kruskalLoop rest F) := by
  induction rest generalizing F with
  | nil => exact hF
  | cons x xs ih =>
    simp only [kruskalLoop]
    split
    · exact ih F hF
    · rename_i hnot
      exact ih (x :: F) (IsForest.cons hF hnot)

theorem kruskalLoop_covers_rest {n : Nat} (rest F : List (Edge n)) :
    ∀ e, e ∈ rest → Reach (kruskalLoop rest F) e.u e.v := by
  induction rest generalizing F with
  | nil => intro e he; cases he
  | cons x xs ih =>
    intro e he
    simp only [kruskalLoop]
    split
    · rename_i hx_reach
      rcases List.mem_cons.mp he with rfl | hxs
      · exact Reach.mono (kruskalLoop_preserves_mem xs F) hx_reach
      · exact ih F e hxs
    · rcases List.mem_cons.mp he with rfl | hxs
      · exact Reach.of_edge (kruskalLoop_preserves_mem xs (e :: F) e (List.mem_cons_self ..))
      · exact ih (x :: F) e hxs

/-- **Theorem 1a:** `kruskal G` is a subgraph of `G`. -/
theorem kruskal_subset {n : Nat} (G : List (Edge n)) :
    ∀ e, e ∈ kruskal G → e ∈ G := by
  intro e he
  rcases kruskalLoop_subset (sortEdges G) [] e he with hs | hnil
  · exact (mem_sortEdges e G).mp hs
  · cases hnil

/-- **Theorem 1b:** `kruskal G` is always an acyclic forest. -/
theorem kruskal_isForest {n : Nat} (G : List (Edge n)) :
    IsForest (kruskal G) :=
  kruskalLoop_isForest (sortEdges G) [] IsForest.nil

/-- **Theorem 1c:** `kruskal G` has the exact same reachability relation as `G`. -/
theorem kruskal_reach_iff {n : Nat} (G : List (Edge n)) (a b : Fin n) :
    Reach (kruskal G) a b ↔ Reach G a b := by
  constructor
  · exact Reach.mono (kruskal_subset G)
  · intro h
    induction h with
    | refl x => exact Reach.refl x
    | @step x y z e he hconn _ ih =>
      have he_reach : Reach (kruskal G) e.u e.v :=
        kruskalLoop_covers_rest (sortEdges G) [] e ((mem_sortEdges e G).mpr he)
      have hxy : Reach (kruskal G) x y := by
        rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_reach
        · exact Reach.symm he_reach
      exact Reach.trans hxy ih

/-- **Corollary:** If `G` is connected, `kruskal G` is a spanning tree of `G`. -/
theorem kruskal_isSpanningTree {n : Nat} {G : List (Edge n)} (hConn : IsConnected G) :
    IsSpanningTree G (kruskal G) :=
  ⟨kruskal_subset G, kruskal_isForest G, fun x y => (kruskal_reach_iff G x y).mpr (hConn x y)⟩

/-! ### MST Optimality via Greedy Safe-Extension & Cut Exchange -/

/--
  Helper: if two `Nodup` lists have the same elements, they have the same `totalWeight`.
-/
private theorem totalWeight_eq_of_subset_nodup {n : Nat} :
    ∀ (L₁ L₂ : List (Edge n)), L₁.Nodup → L₂.Nodup →
      (∀ e, e ∈ L₁ ↔ e ∈ L₂) → totalWeight L₁ = totalWeight L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _ hiff
    cases L₂ with
    | nil => rfl
    | cons x _ => exact False.elim ((hiff x).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons a L₁' ih =>
    intro L₂ hnd₁ hnd₂ hiff
    have ha_not_L₁' : a ∉ L₁' := (List.nodup_cons.mp hnd₁).1
    have hnd₁' : L₁'.Nodup := (List.nodup_cons.mp hnd₁).2
    have ha_L₂ : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
    rcases List.append_of_mem ha_L₂ with ⟨A, B, rfl⟩
    have hnd_ab : (A ++ B).Nodup := by
      have h1 := List.nodup_append.mp hnd₂
      rcases h1 with ⟨hndA, hndB', hdis⟩
      rcases List.nodup_cons.mp hndB' with ⟨_, hndB⟩
      exact List.nodup_append.mpr ⟨hndA, hndB, fun x hxA y hyB => hdis x hxA y (List.mem_cons_of_mem a hyB)⟩
    have ha_not_ab : a ∉ A ++ B := by
      have h1 := List.nodup_append.mp hnd₂
      rcases h1 with ⟨_, hndB', hdis⟩
      rcases List.nodup_cons.mp hndB' with ⟨haB, _⟩
      intro hmem
      rcases List.mem_append.mp hmem with hA | hB
      · exact hdis a hA a (List.mem_cons_self ..) rfl
      · exact haB hB
    have hiff' : ∀ e, e ∈ L₁' ↔ e ∈ A ++ B := by
      intro e
      constructor
      · intro he
        have he_ne : e ≠ a := fun h => ha_not_L₁' (h ▸ he)
        have he_AB : e ∈ A ++ a :: B := (hiff e).mp (List.mem_cons_of_mem a he)
        rcases List.mem_append.mp he_AB with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact False.elim (he_ne rfl)
          · exact List.mem_append_right _ hB'
      · intro he
        have he_ne : e ≠ a := fun h => ha_not_ab (h ▸ he)
        have he_aL : e ∈ a :: L₁' := (hiff e).mpr (by
          rcases List.mem_append.mp he with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem a hB))
        rcases List.mem_cons.mp he_aL with rfl | hL
        · exact False.elim (he_ne rfl)
        · exact hL
    have hw_eq := ih (A ++ B) hnd₁' hnd_ab hiff'
    simp only [totalWeight, totalWeight_append] at hw_eq ⊢
    omega

/--
  If spanning tree `K` is a subset of a forest `T`, then `K` and `T` have the exact same edges.
-/
theorem spanningTree_subset_forest_eq {n : Nat} {G K T : List (Edge n)}
    (hK : IsSpanningTree G K) (hT : IsForest T)
    (hsub : ∀ e, e ∈ K → e ∈ T) :
    ∀ e, e ∈ K ↔ e ∈ T := by
  intro e
  refine ⟨hsub e, fun heT => Classical.byContradiction fun heK => ?_⟩
  rcases List.append_of_mem heT with ⟨A, B, hT_eq⟩
  rcases hT.split_disconnects hT_eq with ⟨_, hdis_e⟩
  have hK_sub_ab : ∀ x, x ∈ K → x ∈ A ++ B := by
    intro x hxK
    have hx_ne : x ≠ e := fun h => heK (h ▸ hxK)
    have hxT : x ∈ A ++ e :: B := hT_eq ▸ hsub x hxK
    rcases List.mem_append.mp hxT with hA | hB
    · exact List.mem_append_left _ hA
    · rcases List.mem_cons.mp hB with rfl | hB'
      · exact False.elim (hx_ne rfl)
      · exact List.mem_append_right _ hB'
  have he_reach_ab : Reach (A ++ B) e.u e.v := Reach.mono hK_sub_ab (hK.2.2 e.u e.v)
  exact hdis_e he_reach_ab

/--
  **Greedy Safe-Extension Invariant for `kruskalLoop`:**
  For any spanning tree `T` of `G` extending the current forest `F`, there exists a
  spanning tree `T*` of `G` extending `kruskalLoop rest F` with `totalWeight T* ≤ totalWeight T`.
-/
private theorem kruskalLoop_extends_optimal {n : Nat} (G : List (Edge n)) :
    ∀ (rest F : List (Edge n)),
      SortedByWeight rest →
      (∀ e, e ∈ rest → e ∈ G) →
      (∀ e, e ∈ G → e ∉ rest → Reach F e.u e.v) →
      ∀ T, IsSpanningTree G T → (∀ e, e ∈ F → e ∈ T) →
        ∃ T', IsSpanningTree G T' ∧
          (∀ e, e ∈ kruskalLoop rest F → e ∈ T') ∧
          totalWeight T' ≤ totalWeight T := by
  intro rest
  induction rest with
  | nil =>
    intro F _ _ _ T hT hFT
    exact ⟨T, hT, hFT, Int.le_refl _⟩
  | cons e rest ih =>
    intro F hsort hrestG hcov T hT hFT
    cases hsort with
    | cons hle_rest hsort_rest =>
      have heG : e ∈ G := hrestG e (List.mem_cons_self ..)
      have hrestG' : ∀ x, x ∈ rest → x ∈ G := fun x hx => hrestG x (List.mem_cons_of_mem e hx)
      simp only [kruskalLoop]
      split
      · -- `e` is skipped because `Reach F e.u e.v`
        rename_i he_reach
        have hcov' : ∀ x, x ∈ G → x ∉ rest → Reach F x.u x.v := by
          intro x hxG hx_not
          by_cases hxe : x = e
          · subst hxe; exact he_reach
          · exact hcov x hxG (fun hmem => by
              rcases List.mem_cons.mp hmem with rfl | hr
              · exact hxe rfl
              · exact hx_not hr)
        exact ih F hsort_rest hrestG' hcov' T hT hFT
      · -- `e` is added to `F` because `¬ Reach F e.u e.v`
        rename_i he_not_reach
        have hcov' : ∀ x, x ∈ G → x ∉ rest → Reach (e :: F) x.u x.v := by
          intro x hxG hx_not
          by_cases hxe : x = e
          · subst hxe; exact Reach.of_edge (List.mem_cons_self ..)
          · exact Reach.mono (fun y hy => List.mem_cons_of_mem e hy)
              (hcov x hxG (fun hmem => by
                rcases List.mem_cons.mp hmem with rfl | hr
                · exact hxe rfl
                · exact hx_not hr))
        by_cases heT : e ∈ T
        · -- `e` is already in `T`
          have hFT' : ∀ x, x ∈ e :: F → x ∈ T := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxF
            · exact heT
            · exact hFT x hxF
          exact ih (e :: F) hsort_rest hrestG' hcov' T hT hFT'
        · -- `e ∉ T`: perform cut-exchange on `T` using cut `S v := Reach F e.u v`
          let S : Fin n → Prop := fun v => Reach F e.u v
          have hSu : S e.u := Reach.refl e.u
          have hSv : ¬ S e.v := he_not_reach
          rcases forest_cut_edge_exists hT.2.1 S (hT.2.2 e.u e.v) hSu hSv with
            ⟨A, f, B, hT_eq, hcross, hdis⟩
          -- `f` cannot have `Reach F f.u f.v`, else `S f.u ↔ S f.v`
          have hf_not_reach : ¬ Reach F f.u f.v := by
            intro hrf
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 (Reach.trans h1 hrf)
            · exact h2 (Reach.trans h1 (Reach.symm hrf))
          -- Hence `f ∈ rest` and `e.w ≤ f.w`
          have hfT : f ∈ T := by rw [hT_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
          have hfG : f ∈ G := hT.1 f hfT
          have hf_in_erest : f ∈ e :: rest :=
            Classical.byContradiction fun hnot => hf_not_reach (hcov f hfG hnot)
          have hf_ne_e : f ≠ e := fun h => heT (h ▸ hfT)
          have hf_rest : f ∈ rest := by
            rcases List.mem_cons.mp hf_in_erest with rfl | hr
            · exact False.elim (hf_ne_e rfl)
            · exact hr
          have hew_le_fw : e.w ≤ f.w := hle_rest f hf_rest
          -- Exchange `f` out of `T` and `e` in
          have hT_ab : IsSpanningTree G (A ++ f :: B) := hT_eq ▸ hT
          rcases spanningTree_exchange hT_ab heG hdis with ⟨hT_new, hwt_eq⟩
          have hwt_le : totalWeight (e :: (A ++ B)) ≤ totalWeight T := by
            rw [hT_eq]
            omega
          -- `(e :: F) ⊆ e :: (A ++ B)` because `f ∉ F`
          have hf_not_F : f ∉ F := fun hfF => hf_not_reach (Reach.of_edge hfF)
          have hFT_new : ∀ x, x ∈ e :: F → x ∈ e :: (A ++ B) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxF
            · exact List.mem_cons_self ..
            · have hx_ne_f : x ≠ f := fun h => hf_not_F (h ▸ hxF)
              have hxT : x ∈ A ++ f :: B := hT_eq ▸ hFT x hxF
              rcases List.mem_append.mp hxT with hA | hB
              · exact List.mem_cons_of_mem e (List.mem_append_left _ hA)
              · rcases List.mem_cons.mp hB with rfl | hB'
                · exact False.elim (hx_ne_f rfl)
                · exact List.mem_cons_of_mem e (List.mem_append_right _ hB')
          rcases ih (e :: F) hsort_rest hrestG' hcov' (e :: (A ++ B)) hT_new hFT_new with
            ⟨T', hT', hsub', hwt'⟩
          exact ⟨T', hT', hsub', Int.le_trans hwt' hwt_le⟩

/--
  **Theorem 2 (Kruskal MST Optimality):**
  If `G` is a connected weighted undirected graph on `Fin n`, then `kruskal G` is a
  spanning tree of `G` whose total weight is at most the total weight of EVERY
  spanning tree `T` of `G`.
-/
theorem kruskal_optimal {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (T : List (Edge n)) (hT : IsSpanningTree G T) :
    totalWeight (kruskal G) ≤ totalWeight T := by
  have hK : IsSpanningTree G (kruskal G) := kruskal_isSpanningTree hConn
  have hsort : SortedByWeight (sortEdges G) := sortedByWeight_sortEdges G
  have hrestG : ∀ e, e ∈ sortEdges G → e ∈ G := fun e he => (mem_sortEdges e G).mp he
  have hcov : ∀ e, e ∈ G → e ∉ sortEdges G → Reach ([] : List (Edge n)) e.u e.v := by
    intro e heG hnot
    exact False.elim (hnot ((mem_sortEdges e G).mpr heG))
  rcases kruskalLoop_extends_optimal G (sortEdges G) [] hsort hrestG hcov T hT
    (fun _ h => by cases h) with ⟨T', hT', hK_sub_T', hwt_le⟩
  have hiff : ∀ e, e ∈ kruskal G ↔ e ∈ T' :=
    spanningTree_subset_forest_eq hK hT'.2.1 hK_sub_T'
  have hwt_eq : totalWeight (kruskal G) = totalWeight T' :=
    totalWeight_eq_of_subset_nodup (kruskal G) T' hK.2.1.nodup hT'.2.1.nodup hiff
  omega

end Kruskal

#print axioms Algorithms.KruskalMSTAlgorithm.kruskal_isForest
#print axioms Algorithms.KruskalMSTAlgorithm.kruskal_reach_iff
#print axioms Algorithms.KruskalMSTAlgorithm.kruskal_isSpanningTree
#print axioms Algorithms.KruskalMSTAlgorithm.kruskal_optimal

end Algorithms.KruskalMSTAlgorithm
