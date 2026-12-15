/-
  Theorem 81: Prim's MST Algorithm — End-to-End Correctness & Optimality
  (Jarník 1930, Prim 1957)

  Formalizes weighted undirected graphs on `Fin n` (`n > 0`), spanning trees,
  tree-growing state `(visited, edges)`, and Prim's greedy step selecting a
  minimum-weight edge crossing `(S, V \ S)`.

  Main results:
  1. `primLoop_invariant`: After `k` steps (`k < n`), `edges` is an acyclic tree
     spanning `visited` with `visited.Nodup`, `visited.length = k + 1`, and
     `edges.length = k`.
  2. `primLoop_safe_mst`: Safe-Edge Invariant — at every step `k` (`k < n`),
     `edges` is a subset of some Minimum Spanning Tree of `G`.
  3. `primMST_isSpanningTree`: For connected `G` (`n > 0`), after `n - 1` steps
     `primMST G start` is a spanning tree of `G`.
  4. `primMST_optimal`: End-to-End Optimality — for connected `G` (`n > 0`),
     `totalWeight (primMST G start) ≤ totalWeight T` for EVERY spanning tree `T` of `G`.

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.PrimMSTAlgorithm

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

/-- Single-edge decomposition of reachability in `e :: L`. -/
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
      · rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨Reach.refl _, hL⟩)
          · exact Or.inr (Or.inl ⟨Reach.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨Reach.refl _, hL⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨Reach.refl _, h2⟩)
      · have hab : Reach L a b := Reach.step hfL hconn (Reach.refl _)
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

theorem IsForest.nodup {n : Nat} {F : List (Edge n)} (hF : IsForest F) : F.Nodup := by
  induction hF with
  | nil => exact List.nodup_nil
  | @cons e F _ hne ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    exact hne (Reach.of_edge hmem)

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
      · have hfF : f ∈ F := by rw [hF_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        exact hne (Reach.trans (Reach.symm (Reach.mono hsub_ab h1))
          (Reach.trans (Reach.of_edge hfF) (Reach.symm (Reach.mono hsub_ab h2))))
      · have hfF : f ∈ F := by rw [hF_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
        exact hne (Reach.trans (Reach.mono hsub_ab h2)
          (Reach.trans (Reach.symm (Reach.of_edge hfF)) (Reach.mono hsub_ab h1)))

/-- A cut predicate `S` is crossed by edge `f`. -/
def CrossesCut {n : Nat} (S : Fin n → Prop) (f : Edge n) : Prop :=
  (S f.u ∧ ¬ S f.v) ∨ (S f.v ∧ ¬ S f.u)

/-- Any path from `a ∈ S` to `b ∉ S` uses at least one edge crossing `S`. -/
theorem reach_crosses_cut {n : Nat} {G : List (Edge n)} {S : Fin n → Prop}
    {a b : Fin n} (h : Reach G a b) (ha : S a) (hb : ¬ S b) :
    ∃ e, e ∈ G ∧ CrossesCut S e := by
  induction h with
  | refl => exact False.elim (hb ha)
  | @step x y z e he hconn _ ih =>
    by_cases hy : S y
    · exact ih hy hb
    · refine ⟨e, he, ?_⟩
      rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ha, hy⟩
      · exact Or.inr ⟨ha, hy⟩

/-- Forest cut-exchange existence lemma. -/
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
      have hsub : ∀ e, e ∈ A' ++ B' → e ∈ T' := by
        intro e he; rw [hT'_eq]
        rcases List.mem_append.mp he with hA | hB
        · exact List.mem_append_left _ hA
        · exact List.mem_append_right _ (List.mem_cons_of_mem f hB)
      rcases reach_cons_iff.mp hreach with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hdis hL
      · exact hg_ne (Reach.trans (Reach.symm (Reach.mono hsub h1))
          (Reach.trans hT'_xy (Reach.symm (Reach.mono hsub h2))))
      · exact hg_ne (Reach.trans (Reach.mono hsub h2)
          (Reach.trans (Reach.symm hT'_xy) (Reach.mono hsub h1)))
    · rcases reach_cons_iff.mp hxy with hL | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact False.elim (hT'_xy hL)
      · by_cases hSgu : S g.u
        · by_cases hSgv : S g.v
          · rcases ih h2 hSgv hSy with ⟨A', f, B', hT'_eq, hcross, hdis⟩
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
          · exact ⟨[], g, T', rfl, Or.inl ⟨hSgu, hSgv⟩, hT'_xy⟩
        · rcases ih h1 hSx hSgu with ⟨A', f, B', hT'_eq, hcross, hdis⟩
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
      · by_cases hSgv : S g.v
        · by_cases hSgu : S g.u
          · rcases ih h2 hSgu hSy with ⟨A', f, B', hT'_eq, hcross, hdis⟩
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
          · exact ⟨[], g, T', rfl, Or.inr ⟨hSgv, hSgu⟩, hT'_xy⟩
        · rcases ih h1 hSx hSgv with ⟨A', f, B', hT'_eq, hcross, hdis⟩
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

/-- `T` is a Minimum Spanning Tree of `G`. -/
def IsMST {n : Nat} (G T : List (Edge n)) : Prop :=
  IsSpanningTree G T ∧ ∀ T', IsSpanningTree G T' → totalWeight T ≤ totalWeight T'

/-- Spanning tree edge exchange lemma. -/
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

/-- A spanning tree contained in a forest has the exact same edge set as that forest. -/
theorem spanningTree_subset_forest_eq {n : Nat} {G T₁ T₂ : List (Edge n)}
    (hT₁ : IsSpanningTree G T₁) (hFor₂ : IsForest T₂)
    (hsub : ∀ e, e ∈ T₁ → e ∈ T₂) :
    ∀ e, e ∈ T₁ ↔ e ∈ T₂ := by
  intro e
  constructor
  · exact hsub e
  · intro he₂
    exact Classical.byContradiction fun he₁ => by
      rcases List.append_of_mem he₂ with ⟨A, B, hT₂_eq⟩
      rcases hFor₂.split_disconnects hT₂_eq with ⟨_, hdis⟩
      have hsub_ab : ∀ x, x ∈ T₁ → x ∈ A ++ B := by
        intro x hx
        have hx2 : x ∈ A ++ e :: B := hT₂_eq ▸ hsub x hx
        rcases List.mem_append.mp hx2 with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact False.elim (he₁ hx)
          · exact List.mem_append_right _ hB'
      exact hdis (Reach.mono hsub_ab (hT₁.2.2 e.u e.v))

/-- Two `Nodup` edge lists with the same membership have equal total weight. -/
theorem totalWeight_eq_of_subset_nodup {n : Nat} :
    ∀ (L₁ L₂ : List (Edge n)), L₁.Nodup → L₂.Nodup → (∀ e, e ∈ L₁ ↔ e ∈ L₂) →
      totalWeight L₁ = totalWeight L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _ hiff
    cases L₂ with
    | nil => rfl
    | cons x _ => exact False.elim ((hiff x).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons e L₁ ih =>
    intro L₂ hnd₁ hnd₂ hiff
    have he₂ : e ∈ L₂ := (hiff e).mp (List.mem_cons_self ..)
    rcases List.append_of_mem he₂ with ⟨A, B, rfl⟩
    have hnd_eL₁ := List.nodup_cons.mp hnd₁
    have hnd_ab : (A ++ B).Nodup := by
      have h1 := (List.nodup_append.mp hnd₂)
      have h2 := List.nodup_cons.mp h1.2.1
      refine List.nodup_append.mpr ⟨h1.1, h2.2, ?_⟩
      intro x hxA y hyB
      exact h1.2.2 x hxA y (List.mem_cons_of_mem e hyB)
    have he_not_ab : e ∉ A ++ B := by
      intro hmem
      have h1 := List.nodup_append.mp hnd₂
      have h2 := List.nodup_cons.mp h1.2.1
      rcases List.mem_append.mp hmem with hA | hB
      · exact h1.2.2 e hA e (List.mem_cons_self ..) rfl
      · exact h2.1 hB
    have hiff' : ∀ x, x ∈ L₁ ↔ x ∈ A ++ B := by
      intro x
      constructor
      · intro hx
        have hxe : x ≠ e := fun h => hnd_eL₁.1 (h ▸ hx)
        have hx2 : x ∈ A ++ e :: B := (hiff x).mp (List.mem_cons_of_mem e hx)
        rcases List.mem_append.mp hx2 with hA | hB
        · exact List.mem_append_left _ hA
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact False.elim (hxe rfl)
          · exact List.mem_append_right _ hB'
      · intro hx
        have hxe : x ≠ e := fun h => he_not_ab (h ▸ hx)
        have hx2 : x ∈ A ++ e :: B := by
          rcases List.mem_append.mp hx with hA | hB
          · exact List.mem_append_left _ hA
          · exact List.mem_append_right _ (List.mem_cons_of_mem e hB)
        rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hx1
        · exact False.elim (hxe rfl)
        · exact hx1
    have hrec := ih (A ++ B) hnd_eL₁.2 hnd_ab hiff'
    simp only [totalWeight, totalWeight_append] at *
    omega

/-! ### Finite Vertex Counting Helpers on `Fin n` -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length := by
  intro L₁
  induction L₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a L₁ ih =>
    intro L₂ hnd hsub
    have hnd' := List.nodup_cons.mp hnd
    have ha₂ : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    rcases List.append_of_mem ha₂ with ⟨A, B, rfl⟩
    have hsub' : ∀ x, x ∈ L₁ → x ∈ A ++ B := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      rcases List.mem_append.mp (hsub x (List.mem_cons_of_mem a hx)) with hA | hB
      · exact List.mem_append_left _ hA
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact False.elim (hxa rfl)
        · exact List.mem_append_right _ hB'
    have hle := ih (A ++ B) hnd'.2 hsub'
    simp only [List.length_cons, List.length_append] at *
    omega

theorem exists_not_mem_of_lt {n : Nat} {S : List (Fin n)}
    (hlt : S.length < n) : ∃ v : Fin n, v ∉ S := by
  exact Classical.byContradiction fun hall => by
    have hsub : ∀ x, x ∈ List.finRange n → x ∈ S := fun x _ =>
      Classical.byContradiction fun hx => hall ⟨x, hx⟩
    have hle := nodup_length_le_of_subset (List.finRange n) S (List.nodup_finRange n) hsub
    rw [List.length_finRange] at hle
    omega

theorem forall_mem_of_nodup_eq {n : Nat} {S : List (Fin n)}
    (hnd : S.Nodup) (heq : S.length = n) : ∀ v : Fin n, v ∈ S := by
  intro v
  exact Classical.byContradiction fun hv => by
    have hnd' : (v :: S).Nodup := List.nodup_cons.mpr ⟨hv, hnd⟩
    have hle := nodup_length_le_of_subset (v :: S) (List.finRange n) hnd'
      (fun x _ => List.mem_finRange x)
    rw [List.length_cons, List.length_finRange, heq] at hle
    omega

/-! ### Prim's Algorithm -/

/-- Decidable check for whether edge `e` crosses the cut `(S, V \ S)`. -/
def isCrossing {n : Nat} (S : List (Fin n)) (e : Edge n) : Bool :=
  (decide (e.u ∈ S) && !decide (e.v ∈ S)) || (decide (e.v ∈ S) && !decide (e.u ∈ S))

theorem isCrossing_eq_true_iff {n : Nat} (S : List (Fin n)) (e : Edge n) :
    isCrossing S e = true ↔ CrossesCut (fun v => v ∈ S) e := by
  simp [isCrossing, CrossesCut]

/-- All edges of `G` crossing the cut `(S, V \ S)`. -/
def crossingEdges {n : Nat} (G : List (Edge n)) (S : List (Fin n)) : List (Edge n) :=
  G.filter (isCrossing S)

theorem mem_crossingEdges {n : Nat} (G : List (Edge n)) (S : List (Fin n)) (e : Edge n) :
    e ∈ crossingEdges G S ↔ e ∈ G ∧ CrossesCut (fun v => v ∈ S) e := by
  simp [crossingEdges, isCrossing_eq_true_iff]

/-- Helper selecting a minimum-weight edge from a non-empty list. -/
def minWeightEdgeAux {n : Nat} (best : Edge n) : List (Edge n) → Edge n
  | [] => best
  | e :: es => if e.w < best.w then minWeightEdgeAux e es else minWeightEdgeAux best es

/-- Minimum-weight edge in a list, or `none` if empty. -/
def minWeightEdge {n : Nat} : List (Edge n) → Option (Edge n)
  | [] => none
  | e :: es => some (minWeightEdgeAux e es)

theorem minWeightEdgeAux_mem {n : Nat} (best : Edge n) (L : List (Edge n)) :
    minWeightEdgeAux best L = best ∨ minWeightEdgeAux best L ∈ L := by
  induction L generalizing best with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    simp only [minWeightEdgeAux]
    split
    · rcases ih e with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem e h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem e h)

theorem minWeightEdgeAux_le_best {n : Nat} (best : Edge n) (L : List (Edge n)) :
    (minWeightEdgeAux best L).w ≤ best.w := by
  induction L generalizing best with
  | nil => exact Int.le_refl _
  | cons e es ih =>
    simp only [minWeightEdgeAux]
    split
    · rename_i hlt
      exact Int.le_trans (ih e) (Int.le_of_lt hlt)
    · exact ih best

theorem minWeightEdgeAux_le_mem {n : Nat} (best : Edge n) (L : List (Edge n)) :
    ∀ f, f ∈ L → (minWeightEdgeAux best L).w ≤ f.w := by
  induction L generalizing best with
  | nil => intro _ hf; cases hf
  | cons e es ih =>
    intro f hf
    simp only [minWeightEdgeAux]
    split
    · rename_i hlt
      rcases List.mem_cons.mp hf with hfe | hfs
      · subst hfe; exact minWeightEdgeAux_le_best f es
      · exact ih e f hfs
    · rename_i hge
      rcases List.mem_cons.mp hf with hfe | hfs
      · subst hfe; exact Int.le_trans (minWeightEdgeAux_le_best best es) (by omega)
      · exact ih best f hfs

theorem minWeightEdge_spec {n : Nat} {L : List (Edge n)} {e : Edge n}
    (h : minWeightEdge L = some e) :
    e ∈ L ∧ ∀ f, f ∈ L → e.w ≤ f.w := by
  cases L with
  | nil => simp [minWeightEdge] at h
  | cons x xs =>
    simp only [minWeightEdge, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · rcases minWeightEdgeAux_mem x xs with h1 | h2
      · rw [h1]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x h2
    · intro f hf
      rcases List.mem_cons.mp hf with hfx | hfs
      · subst hfx; exact minWeightEdgeAux_le_best f xs
      · exact minWeightEdgeAux_le_mem x xs f hfs

theorem minWeightEdge_isSome_of_exists {n : Nat} {L : List (Edge n)}
    (hex : ∃ f, f ∈ L) : ∃ e, minWeightEdge L = some e := by
  cases L with
  | nil => rcases hex with ⟨_, h⟩; cases h
  | cons x xs => exact ⟨minWeightEdgeAux x xs, rfl⟩

/-- Tree-growing state `(S, edges)` of Prim's algorithm. -/
structure PrimState (n : Nat) where
  visited : List (Fin n)
  edges : List (Edge n)

/-- One greedy step of Prim's algorithm: add a minimum-weight edge crossing `(S, V \ S)`. -/
def primStep {n : Nat} (G : List (Edge n)) (st : PrimState n) : PrimState n :=
  match minWeightEdge (crossingEdges G st.visited) with
  | none => st
  | some e =>
    let newV := if e.u ∈ st.visited then e.v else e.u
    { visited := newV :: st.visited, edges := e :: st.edges }

/-- Run `k` greedy steps of Prim's algorithm. -/
def primLoop {n : Nat} (G : List (Edge n)) : Nat → PrimState n → PrimState n
  | 0, st => st
  | k + 1, st => primLoop G k (primStep G st)

/-- Prim's MST algorithm starting from vertex `start : Fin n`. -/
def primMST {n : Nat} (G : List (Edge n)) (start : Fin n) : List (Edge n) :=
  (primLoop G (n - 1) ⟨[start], []⟩).edges

/-! ### Part 1: Tree-Growing Invariant -/

/--
  Structural invariant of Prim's state after `k` steps:
  - `visited` is duplicate-free with size `k + 1`
  - `edges` is an acyclic forest of `k` edges from `G`
  - all endpoints of `edges` lie in `visited`
  - `edges` connects every pair of vertices in `visited` (spanning tree of `visited`).
-/
structure PrimInv {n : Nat} (G : List (Edge n)) (st : PrimState n) (k : Nat) : Prop where
  nodup : st.visited.Nodup
  size_visited : st.visited.length = k + 1
  sub_G : ∀ e, e ∈ st.edges → e ∈ G
  forest : IsForest st.edges
  size_edges : st.edges.length = k
  endpoints_in : ∀ e, e ∈ st.edges → e.u ∈ st.visited ∧ e.v ∈ st.visited
  spans : ∀ x, x ∈ st.visited → ∀ y, y ∈ st.visited → Reach st.edges x y

/-- If all edges of `F` have endpoints in `S`, reachability from `x ∈ S` stays in `S`. -/
theorem reach_stays_in {n : Nat} {F : List (Edge n)} {S : List (Fin n)}
    (hend : ∀ e, e ∈ F → e.u ∈ S ∧ e.v ∈ S) {x y : Fin n}
    (h : Reach F x y) (hx : x ∈ S) : y ∈ S := by
  induction h with
  | refl => exact hx
  | @step a b c e he hconn _ ih =>
    have hb : b ∈ S := by
      rcases hend e he with ⟨hu, hv⟩
      rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv
      · exact hu
    exact ih hb

/-- Initial state `⟨[start], []⟩` satisfies `PrimInv G _ 0`. -/
theorem primInv_init {n : Nat} (G : List (Edge n)) (start : Fin n) :
    PrimInv G ⟨[start], []⟩ 0 where
  nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  size_visited := rfl
  sub_G := fun _ h => by cases h
  forest := IsForest.nil
  size_edges := rfl
  endpoints_in := fun _ h => by cases h
  spans := fun x hx y hy => by
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy
    exact Reach.refl _

/-- When `|S| < n` and `G` is connected, there exists a crossing edge in `G`. -/
theorem crossingEdges_exists {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    {st : PrimState n} {k : Nat} (hInv : PrimInv G st k) (hlt : k + 1 < n) :
    ∃ e, minWeightEdge (crossingEdges G st.visited) = some e := by
  have hlen : st.visited.length < n := by rw [hInv.size_visited]; exact hlt
  rcases exists_not_mem_of_lt hlen with ⟨v, hv⟩
  have hex_s : ∃ s, s ∈ st.visited := by
    have hsz := hInv.size_visited
    cases hvis : st.visited with
    | nil => rw [hvis] at hsz; exact Nat.noConfusion hsz
    | cons s _ => exact ⟨s, List.mem_cons_self ..⟩
  rcases hex_s with ⟨s, hs⟩
  rcases reach_crosses_cut (hConn s v) hs hv with ⟨e₀, he₀G, hcross⟩
  exact minWeightEdge_isSome_of_exists ⟨e₀, (mem_crossingEdges G st.visited e₀).mpr ⟨he₀G, hcross⟩⟩

/-- One step of Prim's algorithm preserves `PrimInv` and increments `k`. -/
theorem primStep_inv {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    {st : PrimState n} {k : Nat} (hInv : PrimInv G st k) (hlt : k + 1 < n) :
    PrimInv G (primStep G st) (k + 1) := by
  rcases crossingEdges_exists hConn hInv hlt with ⟨e, hmin⟩
  rcases minWeightEdge_spec hmin with ⟨he_cross, _⟩
  rcases (mem_crossingEdges G st.visited e).mp he_cross with ⟨heG, hcross⟩
  simp only [primStep, hmin]
  have hnew_not_mem : (if e.u ∈ st.visited then e.v else e.u) ∉ st.visited := by
    rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simp [hu, hv]
    · simp [hu]
  have hold_mem : (if e.u ∈ st.visited then e.u else e.v) ∈ st.visited := by
    rcases hcross with ⟨hu, _⟩ | ⟨hv, hu⟩
    · simp [hu]
    · simp [hu, hv]
  have hnot_reach : ¬ Reach st.edges e.u e.v := by
    intro hr
    rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hv (reach_stays_in hInv.endpoints_in hr hu)
    · exact hu (reach_stays_in hInv.endpoints_in (Reach.symm hr) hv)
  refine
    { nodup := List.nodup_cons.mpr ⟨hnew_not_mem, hInv.nodup⟩
      size_visited := by simp [hInv.size_visited]
      sub_G := fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact heG
        · exact hInv.sub_G f hf'
      forest := IsForest.cons hInv.forest hnot_reach
      size_edges := by simp [hInv.size_edges]
      endpoints_in := fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · rcases hcross with ⟨hu, _⟩ | ⟨hv, hu⟩
          · simp [hu]
          · simp [hu, hv]
        · rcases hInv.endpoints_in f hf' with ⟨hu, hv⟩
          exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
      spans := fun x hx y hy => by
        have hsub_e : ∀ f, f ∈ st.edges → f ∈ e :: st.edges := fun _ hf => List.mem_cons_of_mem e hf
        have hnew_to_old : Reach (e :: st.edges)
            (if e.u ∈ st.visited then e.v else e.u)
            (if e.u ∈ st.visited then e.u else e.v) := by
          rcases hcross with ⟨hu, _⟩ | ⟨_, hu⟩
          · simp [hu]; exact Reach.symm (Reach.of_edge (List.mem_cons_self ..))
          · simp [hu]; exact Reach.of_edge (List.mem_cons_self ..)
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Reach.refl _
          · exact Reach.trans hnew_to_old (Reach.mono hsub_e (hInv.spans _ hold_mem y hy'))
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact Reach.trans (Reach.mono hsub_e (hInv.spans x hx' _ hold_mem)) (Reach.symm hnew_to_old)
          · exact Reach.mono hsub_e (hInv.spans x hx' y hy') }

/-- General loop invariant: `m` steps from a `k`-state gives a `(k + m)`-state when `k + m < n`. -/
theorem primLoop_inv_aux {n : Nat} {G : List (Edge n)} (hConn : IsConnected G) :
    ∀ (m : Nat) (st : PrimState n) (k : Nat),
      PrimInv G st k → k + m < n → PrimInv G (primLoop G m st) (k + m) := by
  intro m
  induction m with
  | zero =>
    intro st k hInv _
    simpa [primLoop] using hInv
  | succ m ih =>
    intro st k hInv hlt
    simp only [primLoop]
    have hstep := primStep_inv hConn hInv (by omega)
    have hrec := ih (primStep G st) (k + 1) hstep (by omega)
    have heq : k + 1 + m = k + (m + 1) := by omega
    rwa [heq] at hrec

/--
  **Theorem 1 (Tree-Growing Invariant):**
  For a connected graph `G` on `Fin n` and any `k < n`, after `k` steps of Prim's
  algorithm starting from `start`, `edges` is an acyclic tree spanning `visited`
  with `|visited| = k + 1` and `|edges| = k`.
-/
theorem primLoop_invariant {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (start : Fin n) {k : Nat} (hk : k < n) :
    PrimInv G (primLoop G k ⟨[start], []⟩) k := by
  have h := primLoop_inv_aux hConn k ⟨[start], []⟩ 0 (primInv_init G start) (by omega)
  simpa using h

/-! ### Part 2: Safe-Edge Invariant -/

/--
  One greedy step preserves extendability to a spanning tree of no greater weight.
-/
theorem primStep_extends_optimal {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    {st : PrimState n} {k : Nat} (hInv : PrimInv G st k) (hlt : k + 1 < n)
    (T : List (Edge n)) (hT : IsSpanningTree G T)
    (hsub : ∀ x, x ∈ st.edges → x ∈ T) :
    ∃ T', IsSpanningTree G T' ∧
      (∀ x, x ∈ (primStep G st).edges → x ∈ T') ∧
      totalWeight T' ≤ totalWeight T := by
  rcases crossingEdges_exists hConn hInv hlt with ⟨e, hmin⟩
  rcases minWeightEdge_spec hmin with ⟨he_cross, hle_all⟩
  rcases (mem_crossingEdges G st.visited e).mp he_cross with ⟨heG, hcross⟩
  simp only [primStep, hmin]
  by_cases heT : e ∈ T
  · refine ⟨T, hT, ?_, Int.le_refl _⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact heT
    · exact hsub x hx'
  · -- Cut-exchange on `T` using cut `S v := v ∈ st.visited`
    have hcut_ex : ∃ A f B, T = A ++ f :: B ∧ CrossesCut (fun v => v ∈ st.visited) f ∧
        ¬ Reach (A ++ B) e.u e.v := by
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact forest_cut_edge_exists hT.2.1 (fun v => v ∈ st.visited) (hT.2.2 e.u e.v) hu hv
      · rcases forest_cut_edge_exists hT.2.1 (fun v => v ∈ st.visited) (hT.2.2 e.v e.u) hv hu with
          ⟨A, f, B, hTeq, hcf, hdis⟩
        exact ⟨A, f, B, hTeq, hcf, fun hr => hdis (Reach.symm hr)⟩
    rcases hcut_ex with ⟨A, f, B, hT_eq, hf_cross, hdis⟩
    have hfT : f ∈ T := by rw [hT_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hfG : f ∈ G := hT.1 f hfT
    have hew_le_fw : e.w ≤ f.w :=
      hle_all f ((mem_crossingEdges G st.visited f).mpr ⟨hfG, hf_cross⟩)
    have hT_ab : IsSpanningTree G (A ++ f :: B) := hT_eq ▸ hT
    rcases spanningTree_exchange hT_ab heG hdis with ⟨hT_new, hwt_eq⟩
    have hf_not_edges : f ∉ st.edges := by
      intro hf_in
      rcases hInv.endpoints_in f hf_in with ⟨hfu, hfv⟩
      rcases hf_cross with ⟨_, hnfv⟩ | ⟨_, hnfu⟩
      · exact hnfv hfv
      · exact hnfu hfu
    refine ⟨e :: (A ++ B), hT_new, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · have hxf : x ≠ f := fun h => hf_not_edges (h ▸ hx')
        have hxT : x ∈ A ++ f :: B := hT_eq ▸ hsub x hx'
        rcases List.mem_append.mp hxT with hA | hB
        · exact List.mem_cons_of_mem e (List.mem_append_left _ hA)
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact False.elim (hxf rfl)
          · exact List.mem_cons_of_mem e (List.mem_append_right _ hB')
    · rw [hT_eq]; omega

/-- Multi-step safe-extension invariant along `primLoop`. -/
theorem primLoop_extends_optimal {n : Nat} {G : List (Edge n)} (hConn : IsConnected G) :
    ∀ (m : Nat) (st : PrimState n) (k : Nat),
      PrimInv G st k → k + m < n →
      ∀ (T : List (Edge n)), IsSpanningTree G T →
        (∀ x, x ∈ st.edges → x ∈ T) →
        ∃ T', IsSpanningTree G T' ∧
          (∀ x, x ∈ (primLoop G m st).edges → x ∈ T') ∧
          totalWeight T' ≤ totalWeight T := by
  intro m
  induction m with
  | zero =>
    intro st k _ _ T hT hsub
    exact ⟨T, hT, hsub, Int.le_refl _⟩
  | succ m ih =>
    intro st k hInv hlt T hT hsub
    simp only [primLoop]
    have hstep_inv := primStep_inv hConn hInv (by omega)
    rcases primStep_extends_optimal hConn hInv (by omega) T hT hsub with
      ⟨T₁, hT₁, hsub₁, hwt₁⟩
    rcases ih (primStep G st) (k + 1) hstep_inv (by omega) T₁ hT₁ hsub₁ with
      ⟨T₂, hT₂, hsub₂, hwt₂⟩
    exact ⟨T₂, hT₂, hsub₂, Int.le_trans hwt₂ hwt₁⟩

/--
  **Theorem 2 (Safe-Edge Invariant):**
  At every step `k` (`k < n`) of Prim's algorithm on a connected graph `G`, if `T` is
  any Minimum Spanning Tree of `G`, then the edges grown so far are a subset of some
  Minimum Spanning Tree `T*` of `G`.
-/
theorem primLoop_safe_mst {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (start : Fin n) {k : Nat} (hk : k < n)
    {T : List (Edge n)} (hMST : IsMST G T) :
    ∃ T', IsMST G T' ∧ ∀ x, x ∈ (primLoop G k ⟨[start], []⟩).edges → x ∈ T' := by
  rcases primLoop_extends_optimal hConn k ⟨[start], []⟩ 0 (primInv_init G start) (by omega)
    T hMST.1 (fun _ h => by cases h) with ⟨T', hT', hsub', hwt'⟩
  refine ⟨T', ⟨hT', fun T'' hT'' => Int.le_trans hwt' (hMST.2 T'' hT'')⟩, hsub'⟩

/-! ### Part 3: End-to-End Correctness & Optimality -/

/--
  **Theorem 3 (Spanning Tree Correctness):**
  For any connected graph `G` on `Fin n` (`n > 0`) and starting vertex `start`,
  `primMST G start` is a spanning tree of `G` with `n - 1` edges.
-/
theorem primMST_isSpanningTree {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (start : Fin n) :
    IsSpanningTree G (primMST G start) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) start.isLt
  have hInv := primLoop_invariant hConn start (k := n - 1) (by omega)
  have hall : ∀ v : Fin n, v ∈ (primLoop G (n - 1) ⟨[start], []⟩).visited :=
    forall_mem_of_nodup_eq hInv.nodup (by rw [hInv.size_visited]; omega)
  exact ⟨hInv.sub_G, hInv.forest, fun x y => hInv.spans x (hall x) y (hall y)⟩

/--
  **Theorem 4 (End-to-End MST Optimality):**
  For any connected weighted undirected graph `G` on `Fin n` (`n > 0`) and any
  starting vertex `start`, `primMST G start` has total weight at most that of
  EVERY spanning tree `T` of `G` (and is therefore a Minimum Spanning Tree of `G`).
-/
theorem primMST_optimal {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (start : Fin n) (T : List (Edge n)) (hT : IsSpanningTree G T) :
    totalWeight (primMST G start) ≤ totalWeight T := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) start.isLt
  have hP : IsSpanningTree G (primMST G start) := primMST_isSpanningTree hConn start
  rcases primLoop_extends_optimal hConn (n - 1) ⟨[start], []⟩ 0 (primInv_init G start)
    (by omega) T hT (fun _ h => by cases h) with ⟨T', hT', hsub', hwt'⟩
  have hiff : ∀ e, e ∈ primMST G start ↔ e ∈ T' :=
    spanningTree_subset_forest_eq hP hT'.2.1 hsub'
  have hwt_eq : totalWeight (primMST G start) = totalWeight T' :=
    totalWeight_eq_of_subset_nodup (primMST G start) T' hP.2.1.nodup hT'.2.1.nodup hiff
  omega

theorem primMST_isMST {n : Nat} {G : List (Edge n)} (hConn : IsConnected G)
    (start : Fin n) :
    IsMST G (primMST G start) :=
  ⟨primMST_isSpanningTree hConn start, primMST_optimal hConn start⟩

#print axioms Algorithms.PrimMSTAlgorithm.primLoop_invariant
#print axioms Algorithms.PrimMSTAlgorithm.primLoop_safe_mst
#print axioms Algorithms.PrimMSTAlgorithm.primMST_isSpanningTree
#print axioms Algorithms.PrimMSTAlgorithm.primMST_optimal
#print axioms Algorithms.PrimMSTAlgorithm.primMST_isMST

end Algorithms.PrimMSTAlgorithm
