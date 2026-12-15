/-
  Theorem 82: Borůvka's Parallel MST Algorithm — Safe Edges & O(log V) Component Halving
  (Borůvka 1926)

  Formalizes weighted undirected graphs on `Fin n` with distinct edge weights,
  connected components of a forest `F` via canonical representatives `compRep`,
  component-cheapest outgoing edge `cheapestEdge`, and one parallel Borůvka round
  `boruvkaRound` adding all cheapest outgoing edges simultaneously.

  Main results:
  1. `unique_mst_safe_edge`: Under distinct edge weights, the minimum-weight edge
     crossing any cut belongs to EVERY MST of `G`.
  2. `boruvkaRound_subset_mst` & `boruvkaRound_isForest`: Adding all component-cheapest
     outgoing edges simultaneously stays inside every MST and preserves acyclicity.
  3. `boruvkaRound_halves_components`: If `G` is connected and `numComponents F ≥ 2`,
     one Borůvka round halves the component count:
     `2 * numComponents (boruvkaRound G F) ≤ numComponents F`
     (i.e. `numComponents (boruvkaRound G F) ≤ numComponents F / 2`).
  4. `boruvkaIter_reaches_mst`: For connected `G` on `Fin n` (`n > 0`) with distinct
     edge weights, after `k` parallel rounds with `n ≤ 2^k`, `boruvkaIter G k []`
     is connected and is the unique Minimum Spanning Tree of `G`.

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.BoruvkaMSTAlgorithm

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

/-- Acyclic forest predicate. -/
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

/-- Any duplicate-free subgraph of a forest is itself an acyclic forest. -/
theorem isForest_of_nodup_subset {n : Nat} {T : List (Edge n)} (hT : IsForest T) :
    ∀ {F : List (Edge n)}, F.Nodup → (∀ e, e ∈ F → e ∈ T) → IsForest F := by
  intro F
  induction F with
  | nil => intro _ _; exact IsForest.nil
  | cons e rest ih =>
    intro hnd hsub
    have hnd' := List.nodup_cons.mp hnd
    have hrest : IsForest rest := ih hnd'.2 (fun x hx => hsub x (List.mem_cons_of_mem e hx))
    refine IsForest.cons hrest ?_
    intro hreach
    have heT : e ∈ T := hsub e (List.mem_cons_self ..)
    rcases List.append_of_mem heT with ⟨A, B, hT_eq⟩
    rcases hT.split_disconnects hT_eq with ⟨_, hdis⟩
    have hsub_ab : ∀ x, x ∈ rest → x ∈ A ++ B := by
      intro x hx
      have hxe : x ≠ e := fun h => hnd'.1 (h ▸ hx)
      have hxT : x ∈ A ++ e :: B := hT_eq ▸ hsub x (List.mem_cons_of_mem e hx)
      rcases List.mem_append.mp hxT with hA | hB
      · exact List.mem_append_left _ hA
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact False.elim (hxe rfl)
        · exact List.mem_append_right _ hB'
    exact hdis (Reach.mono hsub_ab hreach)

/-- A cut predicate `S` is crossed by edge `f`. -/
def CrossesCut {n : Nat} (S : Fin n → Prop) (f : Edge n) : Prop :=
  (S f.u ∧ ¬ S f.v) ∨ (S f.v ∧ ¬ S f.u)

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

/-- Connectivity, spanning tree, MST, and distinct edge weights. -/
def IsConnected {n : Nat} (G : List (Edge n)) : Prop :=
  ∀ x y : Fin n, Reach G x y

def IsSpanningTree {n : Nat} (G T : List (Edge n)) : Prop :=
  (∀ e, e ∈ T → e ∈ G) ∧ IsForest T ∧ IsConnected T

def IsMST {n : Nat} (G T : List (Edge n)) : Prop :=
  IsSpanningTree G T ∧ ∀ T', IsSpanningTree G T' → totalWeight T ≤ totalWeight T'

/-- All edges in `G` have pairwise distinct weights. -/
def DistinctWeights {n : Nat} (G : List (Edge n)) : Prop :=
  ∀ e₁, e₁ ∈ G → ∀ e₂, e₂ ∈ G → e₁.w = e₂.w → e₁ = e₂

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
      have h1 := List.nodup_append.mp hnd₂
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

/-! ### Part 1: Unique-MST Safe Edge Property -/

/--
  **Theorem 1 (Unique-MST Safe Edge):**
  Under distinct edge weights (`DistinctWeights G`), if `e ∈ G` is the minimum-weight
  edge crossing a cut `S`, then `e` belongs to EVERY Minimum Spanning Tree `T` of `G`.
-/
theorem unique_mst_safe_edge {n : Nat} {G : List (Edge n)} (hDist : DistinctWeights G)
    (S : Fin n → Prop) {e : Edge n} (heG : e ∈ G) (hcross : CrossesCut S e)
    (hmin : ∀ f, f ∈ G → CrossesCut S f → e.w ≤ f.w)
    {T : List (Edge n)} (hMST : IsMST G T) :
    e ∈ T := by
  exact Classical.byContradiction fun heT => by
    have hcut_ex : ∃ A f B, T = A ++ f :: B ∧ CrossesCut S f ∧ ¬ Reach (A ++ B) e.u e.v := by
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact forest_cut_edge_exists hMST.1.2.1 S (hMST.1.2.2 e.u e.v) hu hv
      · rcases forest_cut_edge_exists hMST.1.2.1 S (hMST.1.2.2 e.v e.u) hv hu with
          ⟨A, f, B, hTeq, hcf, hdis⟩
        exact ⟨A, f, B, hTeq, hcf, fun hr => hdis (Reach.symm hr)⟩
    rcases hcut_ex with ⟨A, f, B, hT_eq, hf_cross, hdis⟩
    have hfT : f ∈ T := by rw [hT_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hfG : f ∈ G := hMST.1.1 f hfT
    have hle : e.w ≤ f.w := hmin f hfG hf_cross
    have hne : e ≠ f := fun h => heT (h ▸ hfT)
    have hne_w : e.w ≠ f.w := fun hw => hne (hDist e heG f hfG hw)
    have hT_ab : IsSpanningTree G (A ++ f :: B) := hT_eq ▸ hMST.1
    rcases spanningTree_exchange hT_ab heG hdis with ⟨hT_new, hwt_eq⟩
    have hopt : totalWeight T ≤ totalWeight (e :: (A ++ B)) := hMST.2 _ hT_new
    rw [hT_eq] at hopt
    omega

/-! ### Minimum-Weight Edge & Deduplication Helpers -/

def minWeightEdgeAux {n : Nat} (best : Edge n) : List (Edge n) → Edge n
  | [] => best
  | e :: es => if e.w < best.w then minWeightEdgeAux e es else minWeightEdgeAux best es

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

/-- Remove duplicate elements from a list while preserving membership. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type} [DecidableEq α] (x : α) (L : List α) :
    x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split
    · rename_i hy
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h; rcases h with rfl | hys
        · exact hy
        · exact hys
    · simp [List.mem_cons, ih]

theorem nodup_dedupList {α : Type} [DecidableEq α] (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hy
      exact List.nodup_cons.mpr ⟨fun h => hy ((mem_dedupList y ys).mp h), ih⟩

/-! ### Connected Components & Parallel Borůvka Round -/

section Boruvka
open Classical

/-- Minimum vertex (by `.val`) in a non-empty list of vertices. -/
def minFinAux {n : Nat} (best : Fin n) : List (Fin n) → Fin n
  | [] => best
  | x :: xs => if x.val < best.val then minFinAux x xs else minFinAux best xs

theorem minFinAux_mem {n : Nat} (best : Fin n) (L : List (Fin n)) :
    minFinAux best L = best ∨ minFinAux best L ∈ L := by
  induction L generalizing best with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [minFinAux]
    split
    · rcases ih x with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem x h)
    · rcases ih best with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem x h)

theorem minFinAux_le_best {n : Nat} (best : Fin n) (L : List (Fin n)) :
    (minFinAux best L).val ≤ best.val := by
  induction L generalizing best with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [minFinAux]
    split
    · rename_i hlt; exact Nat.le_trans (ih x) (Nat.le_of_lt hlt)
    · exact ih best

theorem minFinAux_le_mem {n : Nat} (best : Fin n) (L : List (Fin n)) :
    ∀ y, y ∈ L → (minFinAux best L).val ≤ y.val := by
  induction L generalizing best with
  | nil => intro _ hy; cases hy
  | cons x xs ih =>
    intro y hy
    simp only [minFinAux]
    split
    · rcases List.mem_cons.mp hy with hyx | hys
      · subst hyx; exact minFinAux_le_best y xs
      · exact ih x y hys
    · rename_i hge
      rcases List.mem_cons.mp hy with hyx | hys
      · subst hyx; exact Nat.le_trans (minFinAux_le_best best xs) (by omega)
      · exact ih best y hys

/-- Canonical representative of the connected component of `v` in forest `F`. -/
noncomputable def compRep {n : Nat} (F : List (Edge n)) (v : Fin n) : Fin n :=
  minFinAux v ((List.finRange n).filter (fun x => decide (Reach F v x)))

theorem compRep_reach {n : Nat} (F : List (Edge n)) (v : Fin n) :
    Reach F v (compRep F v) := by
  unfold compRep
  rcases minFinAux_mem v ((List.finRange n).filter (fun x => decide (Reach F v x))) with h | h
  · rw [h]; exact Reach.refl v
  · have hmem := List.mem_filter.mp h
    exact of_decide_eq_true hmem.2

theorem compRep_le {n : Nat} (F : List (Edge n)) {v x : Fin n} (h : Reach F v x) :
    (compRep F v).val ≤ x.val := by
  unfold compRep
  exact minFinAux_le_mem v _ x (List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true h⟩)

theorem compRep_eq_iff {n : Nat} (F : List (Edge n)) (u v : Fin n) :
    compRep F u = compRep F v ↔ Reach F u v := by
  constructor
  · intro heq
    exact Reach.trans (compRep_reach F u) (heq ▸ Reach.symm (compRep_reach F v))
  · intro huv
    apply Fin.ext
    exact Nat.le_antisymm
      (compRep_le F (Reach.trans huv (compRep_reach F v)))
      (compRep_le F (Reach.trans (Reach.symm huv) (compRep_reach F u)))

theorem compRep_idem {n : Nat} (F : List (Edge n)) (v : Fin n) :
    compRep F (compRep F v) = compRep F v :=
  (compRep_eq_iff F (compRep F v) v).mpr (Reach.symm (compRep_reach F v))

/-- List of canonical connected component representatives of `F`. -/
noncomputable def compReps {n : Nat} (F : List (Edge n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (compRep F v = v))

/-- Number of connected components of `F`. -/
noncomputable def numComponents {n : Nat} (F : List (Edge n)) : Nat :=
  (compReps F).length

theorem nodup_filter {α : Type} {p : α → Bool} :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a L ih =>
    intro hnd
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.filter]
    cases p a with
    | false => exact ih hnd'.2
    | true =>
      exact List.nodup_cons.mpr ⟨fun h => hnd'.1 (List.mem_filter.mp h).1, ih hnd'.2⟩

theorem compReps_nodup {n : Nat} (F : List (Edge n)) : (compReps F).Nodup :=
  nodup_filter (List.nodup_finRange n)

theorem mem_compReps {n : Nat} (F : List (Edge n)) (r : Fin n) :
    r ∈ compReps F ↔ compRep F r = r := by
  simp [compReps, List.mem_finRange]

theorem numComponents_nil {n : Nat} : numComponents ([] : List (Edge n)) = n := by
  have hrep : ∀ v : Fin n, compRep ([] : List (Edge n)) v = v := by
    intro v
    have hr := compRep_reach ([] : List (Edge n)) v
    generalize h : compRep ([] : List (Edge n)) v = u at hr
    cases hr with
    | refl => rfl
    | step hm => cases hm
  have hfilt : compReps ([] : List (Edge n)) = List.finRange n := by
    unfold compReps
    have htrue : ∀ x ∈ List.finRange n, decide (compRep ([] : List (Edge n)) x = x) = true := by
      intro x _; simp [hrep x]
    exact List.filter_eq_self.mpr htrue
  unfold numComponents
  rw [hfilt, List.length_finRange]

theorem isConnected_of_numComponents_le_one {n : Nat} {F : List (Edge n)}
    (hle : numComponents F ≤ 1) : IsConnected F := by
  intro x y
  apply (compRep_eq_iff F x y).mp
  have hx : compRep F x ∈ compReps F := (mem_compReps F _).mpr (compRep_idem F x)
  have hy : compRep F y ∈ compReps F := (mem_compReps F _).mpr (compRep_idem F y)
  cases hL : compReps F with
  | nil => rw [hL] at hx; cases hx
  | cons r rest =>
    cases rest with
    | nil =>
      rw [hL] at hx hy
      simp only [List.mem_singleton] at hx hy
      rw [hx, hy]
    | cons r2 rest2 =>
      unfold numComponents at hle
      rw [hL] at hle
      simp at hle

/-- Edges of `G` outgoing from the component of `r` in `F`. -/
noncomputable def outgoingEdges {n : Nat} (G F : List (Edge n)) (r : Fin n) : List (Edge n) :=
  G.filter (fun e => decide (CrossesCut (fun x => Reach F r x) e))

theorem mem_outgoingEdges {n : Nat} (G F : List (Edge n)) (r : Fin n) (e : Edge n) :
    e ∈ outgoingEdges G F r ↔ e ∈ G ∧ CrossesCut (fun x => Reach F r x) e := by
  simp [outgoingEdges]

/-- Component-cheapest outgoing edge from component `r` in forest `F`. -/
noncomputable def cheapestEdge {n : Nat} (G F : List (Edge n)) (r : Fin n) : Option (Edge n) :=
  minWeightEdge (outgoingEdges G F r)

/-- All cheapest outgoing edges collected in parallel across all components of `F`. -/
noncomputable def roundNewEdges {n : Nat} (G F : List (Edge n)) : List (Edge n) :=
  (compReps F).filterMap (cheapestEdge G F)

/-- One parallel Borůvka round: add all component-cheapest outgoing edges simultaneously. -/
noncomputable def boruvkaRound {n : Nat} (G F : List (Edge n)) : List (Edge n) :=
  dedupList (roundNewEdges G F ++ F)

theorem mem_boruvkaRound {n : Nat} (G F : List (Edge n)) (e : Edge n) :
    e ∈ boruvkaRound G F ↔ e ∈ F ∨ ∃ r, r ∈ compReps F ∧ cheapestEdge G F r = some e := by
  unfold boruvkaRound roundNewEdges
  rw [mem_dedupList, List.mem_append, List.mem_filterMap]
  constructor
  · intro h; rcases h with hnew | hF
    · exact Or.inr hnew
    · exact Or.inl hF
  · intro h; rcases h with hF | hnew
    · exact Or.inr hF
    · exact Or.inl hnew

/--
  **Theorem 2a (Borůvka Parallel Safe-Edge Preservation):**
  Under distinct edge weights, if `F` is a subset of an MST `T` of `G`, then adding
  ALL component-cheapest outgoing edges simultaneously stays inside `T`.
-/
theorem boruvkaRound_subset_mst {n : Nat} {G F T : List (Edge n)}
    (hDist : DistinctWeights G) (hMST : IsMST G T)
    (hsub : ∀ e, e ∈ F → e ∈ T) :
    ∀ e, e ∈ boruvkaRound G F → e ∈ T := by
  intro e he
  rcases (mem_boruvkaRound G F e).mp he with hF | ⟨r, _, hcheap⟩
  · exact hsub e hF
  · rcases minWeightEdge_spec hcheap with ⟨he_out, hle_all⟩
    rcases (mem_outgoingEdges G F r e).mp he_out with ⟨heG, hcross⟩
    refine unique_mst_safe_edge hDist (fun x => Reach F r x) heG hcross ?_ hMST
    intro f hfG hf_cross
    exact hle_all f ((mem_outgoingEdges G F r f).mpr ⟨hfG, hf_cross⟩)

/--
  **Theorem 2b (Borůvka Parallel Acyclicity):**
  Under distinct edge weights, if `F ⊆ T` for some MST `T` of `G`, then
  `boruvkaRound G F` is an acyclic forest (`IsForest`).
-/
theorem boruvkaRound_isForest {n : Nat} {G F T : List (Edge n)}
    (hDist : DistinctWeights G) (hMST : IsMST G T)
    (hsub : ∀ e, e ∈ F → e ∈ T) :
    IsForest (boruvkaRound G F) :=
  isForest_of_nodup_subset hMST.1.2.1 (nodup_dedupList _)
    (boruvkaRound_subset_mst hDist hMST hsub)

/-! ### Part 2: Component Halving (`c' ≤ c / 2`) -/

/-- Removing elements satisfying `p = false` drops length by at least 2 when two distinct elements fail `p`. -/
theorem filter_length_add_two_le {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (A : List α) {a₁ a₂ : α}, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
      p a₁ = false → p a₂ = false →
      (A.filter p).length + 2 ≤ A.length := by
  intro A
  induction A with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro a₁ a₂ h1 h2 hne hp1 hp2
    have hle_filter : ∀ L : List α, (L.filter p).length ≤ L.length := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons y ys ihy =>
        simp only [List.filter]
        cases p y <;> simp <;> omega
    have hdrop1 : ∀ (L : List α) {a : α}, a ∈ L → p a = false → (L.filter p).length + 1 ≤ L.length := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons y ys ihy =>
        intro a ha hpa
        simp only [List.filter]
        rcases List.mem_cons.mp ha with rfl | hays
        · simp [hpa]; exact hle_filter ys
        · cases p y with
          | false => simp; have := hle_filter ys; omega
          | true => simp; have := ihy hays hpa; omega
    simp only [List.filter]
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with h2eq | h2'
      · exact False.elim (hne h2eq.symm)
      · simp [hp1]
        have := hdrop1 xs h2' hp2
        omega
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · simp [hp2]
        have := hdrop1 xs h1' hp1
        omega
      · cases p x with
        | false =>
          simp
          have := ih h1' h2' hne hp1 hp2
          omega
        | true =>
          simp
          have := ih h1' h2' hne hp1 hp2
          omega

/-- If every element of a `Nodup` list `B` has at least 2 distinct preimages in `A`, then `2 * |B| ≤ |A|`. -/
theorem two_mul_length_le_of_fibers {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    ∀ (B : List β) (A : List α), B.Nodup →
      (∀ b, b ∈ B → ∃ a₁, a₁ ∈ A ∧ ∃ a₂, a₂ ∈ A ∧ a₁ ≠ a₂ ∧ f a₁ = b ∧ f a₂ = b) →
      2 * B.length ≤ A.length := by
  intro B
  induction B with
  | nil => intro _ _ _; simp
  | cons b B' ih =>
    intro A hB hfib
    have hB' := List.nodup_cons.mp hB
    rcases hfib b (List.mem_cons_self ..) with ⟨a₁, ha₁, a₂, ha₂, hne, hf₁, hf₂⟩
    let p : α → Bool := fun a => decide (f a ≠ b)
    let A' := A.filter p
    have hdrop : A'.length + 2 ≤ A.length :=
      filter_length_add_two_le p A ha₁ ha₂ hne
        (by simp [p, hf₁]) (by simp [p, hf₂])
    have hfib' : ∀ b', b' ∈ B' → ∃ x₁, x₁ ∈ A' ∧ ∃ x₂, x₂ ∈ A' ∧ x₁ ≠ x₂ ∧ f x₁ = b' ∧ f x₂ = b' := by
      intro b' hb'
      have hb'_ne : b' ≠ b := fun h => hB'.1 (h ▸ hb')
      rcases hfib b' (List.mem_cons_of_mem b hb') with ⟨x₁, hx₁, x₂, hx₂, hxne, hfx₁, hfx₂⟩
      refine ⟨x₁, List.mem_filter.mpr ⟨hx₁, by simp [p, hfx₁, hb'_ne]⟩,
              x₂, List.mem_filter.mpr ⟨hx₂, by simp [p, hfx₂, hb'_ne]⟩, hxne, hfx₁, hfx₂⟩
    have hrec := ih A' hB'.2 hfib'
    simp only [List.length_cons]
    omega

/--
  **Theorem 3 (Component Halving):**
  If `G` is connected and `F` currently has `numComponents F ≥ 2` connected components,
  then one parallel Borůvka round reduces the component count by at least a factor of 2:
  `2 * numComponents (boruvkaRound G F) ≤ numComponents F`
  (equivalently `numComponents (boruvkaRound G F) ≤ numComponents F / 2`).
-/
theorem boruvkaRound_halves_components {n : Nat} {G F : List (Edge n)}
    (hConn : IsConnected G) (hge : 2 ≤ numComponents F) :
    2 * numComponents (boruvkaRound G F) ≤ numComponents F := by
  let F' := boruvkaRound G F
  have hF_sub_F' : ∀ e, e ∈ F → e ∈ F' := fun e he => (mem_boruvkaRound G F e).mpr (Or.inl he)
  refine two_mul_length_le_of_fibers (compRep F') (compReps F') (compReps F)
    (compReps_nodup F') ?_
  intro r' hr'
  have hr'_idem : compRep F' r' = r' := (mem_compReps F' r').mp hr'
  let r₁ := compRep F r'
  have hr₁_mem : r₁ ∈ compReps F := (mem_compReps F r₁).mpr (compRep_idem F r')
  have hr₁_map : compRep F' r₁ = r' := by
    have hreach : Reach F' r₁ r' := Reach.mono hF_sub_F' (Reach.symm (compRep_reach F r'))
    rw [(compRep_eq_iff F' r₁ r').mpr hreach, hr'_idem]
  -- Since `numComponents F ≥ 2`, there exists another component representative `s ≠ r₁`
  have hex_other : ∃ s, s ∈ compReps F ∧ s ≠ r₁ := by
    cases hL : compReps F with
    | nil => unfold numComponents at hge; rw [hL] at hge; simp at hge
    | cons a rest =>
      cases rest with
      | nil => unfold numComponents at hge; rw [hL] at hge; simp at hge
      | cons b rest' =>
        have hnd := compReps_nodup F
        rw [hL] at hnd
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        by_cases ha : a = r₁
        · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..),
            fun hb => hab (ha.trans hb.symm)⟩
        · exact ⟨a, List.mem_cons_self .., ha⟩
  rcases hex_other with ⟨s, hs_mem, hs_ne⟩
  have hnot_reach_s : ¬ Reach F r₁ s := by
    intro hr
    have heq := (compRep_eq_iff F r₁ s).mpr hr
    rw [(mem_compReps F r₁).mp hr₁_mem, (mem_compReps F s).mp hs_mem] at heq
    exact hs_ne heq.symm
  -- Connectivity of `G` yields a cheapest outgoing edge `e` from `r₁`'s component
  rcases reach_crosses_cut (hConn r₁ s) (Reach.refl r₁) hnot_reach_s with ⟨e₀, he₀G, hcross₀⟩
  rcases minWeightEdge_isSome_of_exists
    ⟨e₀, (mem_outgoingEdges G F r₁ e₀).mpr ⟨he₀G, hcross₀⟩⟩ with ⟨e, hcheap⟩
  rcases minWeightEdge_spec hcheap with ⟨he_out, _⟩
  rcases (mem_outgoingEdges G F r₁ e).mp he_out with ⟨_, he_cross⟩
  have heF' : e ∈ F' := (mem_boruvkaRound G F e).mpr (Or.inr ⟨r₁, hr₁_mem, hcheap⟩)
  -- Pick the endpoint `w` of `e` outside `r₁`'s component
  have hex_w : ∃ w, ¬ Reach F r₁ w ∧ Reach F' r₁ w := by
    rcases he_cross with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨e.v, hv, Reach.trans (Reach.mono hF_sub_F' hu) (Reach.of_edge heF')⟩
    · exact ⟨e.u, hu, Reach.trans (Reach.mono hF_sub_F' hv) (Reach.symm (Reach.of_edge heF'))⟩
  rcases hex_w with ⟨w, hw_not_F, hw_F'⟩
  let r₂ := compRep F w
  have hr₂_mem : r₂ ∈ compReps F := (mem_compReps F r₂).mpr (compRep_idem F w)
  have hr₁_ne_r₂ : r₁ ≠ r₂ := by
    intro heq
    exact hw_not_F (heq ▸ Reach.symm (compRep_reach F w))
  have hr₂_map : compRep F' r₂ = r' := by
    have hreach : Reach F' r₁ r₂ :=
      Reach.trans hw_F' (Reach.mono hF_sub_F' (compRep_reach F w))
    rw [← (compRep_eq_iff F' r₁ r₂).mpr hreach, hr₁_map]
  exact ⟨r₁, hr₁_mem, r₂, hr₂_mem, hr₁_ne_r₂, hr₁_map, hr₂_map⟩

theorem boruvkaRound_halves_div {n : Nat} {G F : List (Edge n)}
    (hConn : IsConnected G) (hge : 2 ≤ numComponents F) :
    numComponents (boruvkaRound G F) ≤ numComponents F / 2 := by
  have h := boruvkaRound_halves_components hConn hge
  omega

/-! ### Part 3: O(log V) Parallel Rounds Convergence to the Unique MST -/

/-- Run `k` parallel Borůvka rounds starting from forest `F`. -/
noncomputable def boruvkaIter {n : Nat} (G : List (Edge n)) : Nat → List (Edge n) → List (Edge n)
  | 0, F => F
  | k + 1, F => boruvkaIter G k (boruvkaRound G F)

theorem boruvkaIter_subset_mst {n : Nat} {G T : List (Edge n)}
    (hDist : DistinctWeights G) (hMST : IsMST G T) :
    ∀ (k : Nat) (F : List (Edge n)),
      (∀ e, e ∈ F → e ∈ T) → ∀ e, e ∈ boruvkaIter G k F → e ∈ T := by
  intro k
  induction k with
  | zero => intro F hsub; exact hsub
  | succ k ih =>
    intro F hsub
    exact ih (boruvkaRound G F) (boruvkaRound_subset_mst hDist hMST hsub)

theorem boruvkaIter_isForest {n : Nat} {G T : List (Edge n)}
    (hDist : DistinctWeights G) (hMST : IsMST G T) (k : Nat) :
    IsForest (boruvkaIter G k []) := by
  cases k with
  | zero => exact IsForest.nil
  | succ k =>
    have hnd : ∀ (m : Nat) (F : List (Edge n)), F.Nodup → (boruvkaIter G m F).Nodup := by
      intro m
      induction m with
      | zero => intro F h; exact h
      | succ m ihm => intro F _; exact ihm (boruvkaRound G F) (nodup_dedupList _)
    exact isForest_of_nodup_subset hMST.1.2.1
      (hnd (k + 1) [] List.nodup_nil)
      (boruvkaIter_subset_mst hDist hMST (k + 1) [] (fun _ h => by cases h))

/-- Component count shrinks monotonically when `numComponents F ≤ 1`. -/
theorem boruvkaRound_components_le_one {n : Nat} {G F : List (Edge n)}
    (hle : numComponents F ≤ 1) : numComponents (boruvkaRound G F) ≤ 1 := by
  have hF_sub : ∀ e, e ∈ F → e ∈ boruvkaRound G F :=
    fun e he => (mem_boruvkaRound G F e).mpr (Or.inl he)
  have hConn' : IsConnected (boruvkaRound G F) :=
    fun x y => Reach.mono hF_sub (isConnected_of_numComponents_le_one hle x y)
  cases hL : compReps (boruvkaRound G F) with
  | nil => unfold numComponents; rw [hL]; exact Nat.zero_le 1
  | cons a rest =>
    cases rest with
    | nil => unfold numComponents; rw [hL]; exact Nat.le_refl 1
    | cons b rest' =>
      have hnd := compReps_nodup (boruvkaRound G F)
      rw [hL] at hnd
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have ha : compRep (boruvkaRound G F) a = a :=
        (mem_compReps _ a).mp (by rw [hL]; exact List.mem_cons_self ..)
      have hb : compRep (boruvkaRound G F) b = b :=
        (mem_compReps _ b).mp (by rw [hL]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))
      have heq := (compRep_eq_iff (boruvkaRound G F) a b).mpr (hConn' a b)
      rw [ha, hb] at heq
      exact False.elim (hab heq)

/-- Exponential decay of component count across `k` Borůvka rounds. -/
theorem boruvkaIter_component_bound {n : Nat} {G : List (Edge n)} (hConn : IsConnected G) :
    ∀ (k : Nat) (F : List (Edge n)),
      numComponents (boruvkaIter G k F) ≤ 1 ∨
      2 ^ k * numComponents (boruvkaIter G k F) ≤ numComponents F := by
  intro k
  induction k with
  | zero =>
    intro F
    exact Or.inr (by simp [boruvkaIter])
  | succ k ih =>
    intro F
    simp only [boruvkaIter]
    by_cases hle1 : numComponents F ≤ 1
    · have h1 := boruvkaRound_components_le_one (G := G) hle1
      rcases ih (boruvkaRound G F) with hdone | hbound
      · exact Or.inl hdone
      · left
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 1 * numComponents (boruvkaIter G k (boruvkaRound G F)) ≤
            2 ^ k * numComponents (boruvkaIter G k (boruvkaRound G F)) :=
          Nat.mul_le_mul_right _ hpos
        omega
    · have hge2 : 2 ≤ numComponents F := by omega
      have hhalf := boruvkaRound_halves_components hConn hge2
      rcases ih (boruvkaRound G F) with hdone | hbound
      · exact Or.inl hdone
      · right
        calc
          2 ^ (k + 1) * numComponents (boruvkaIter G k (boruvkaRound G F))
              = 2 * (2 ^ k * numComponents (boruvkaIter G k (boruvkaRound G F))) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
          _ ≤ 2 * numComponents (boruvkaRound G F) := Nat.mul_le_mul_left 2 hbound
          _ ≤ numComponents F := hhalf

/--
  **Theorem 4 (Logarithmic Parallel Convergence to the Unique MST):**
  For a connected graph `G` on `Fin n` with distinct edge weights and any MST `T`,
  after `k` parallel Borůvka rounds with `n < 2 ^ (k + 1)` (in particular `k = ⌊log₂ n⌋`,
  or `n ≤ 2 ^ k`), `boruvkaIter G k []` is an MST of `G` with the exact same edge set as `T`.
-/
theorem boruvkaIter_reaches_mst {n : Nat} {G T : List (Edge n)}
    (hConn : IsConnected G) (hDist : DistinctWeights G) (hMST : IsMST G T)
    {k : Nat} (hk : n < 2 ^ (k + 1)) :
    IsMST G (boruvkaIter G k []) ∧ ∀ e, e ∈ boruvkaIter G k [] ↔ e ∈ T := by
  have hle1 : numComponents (boruvkaIter G k []) ≤ 1 := by
    rcases boruvkaIter_component_bound hConn k [] with h1 | hbound
    · exact h1
    · rw [numComponents_nil] at hbound
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      exact Classical.byContradiction fun hgt => by
        have hge2 : 2 ≤ numComponents (boruvkaIter G k []) := by omega
        have hmul : 2 ^ k * 2 ≤ 2 ^ k * numComponents (boruvkaIter G k []) :=
          Nat.mul_le_mul_left _ hge2
        omega
  have hFor : IsForest (boruvkaIter G k []) := boruvkaIter_isForest hDist hMST k
  have hsubT : ∀ e, e ∈ boruvkaIter G k [] → e ∈ T :=
    boruvkaIter_subset_mst hDist hMST k [] (fun _ h => by cases h)
  have hsubG : ∀ e, e ∈ boruvkaIter G k [] → e ∈ G := fun e he => hMST.1.1 e (hsubT e he)
  have hST : IsSpanningTree G (boruvkaIter G k []) :=
    ⟨hsubG, hFor, isConnected_of_numComponents_le_one hle1⟩
  have hiff : ∀ e, e ∈ boruvkaIter G k [] ↔ e ∈ T :=
    spanningTree_subset_forest_eq hST hMST.1.2.1 hsubT
  have hwt : totalWeight (boruvkaIter G k []) = totalWeight T :=
    totalWeight_eq_of_subset_nodup _ _ hFor.nodup hMST.1.2.1.nodup hiff
  exact ⟨⟨hST, fun T' hT' => hwt ▸ hMST.2 T' hT'⟩, hiff⟩

end Boruvka

#print axioms Algorithms.BoruvkaMSTAlgorithm.unique_mst_safe_edge
#print axioms Algorithms.BoruvkaMSTAlgorithm.boruvkaRound_subset_mst
#print axioms Algorithms.BoruvkaMSTAlgorithm.boruvkaRound_isForest
#print axioms Algorithms.BoruvkaMSTAlgorithm.boruvkaRound_halves_components
#print axioms Algorithms.BoruvkaMSTAlgorithm.boruvkaRound_halves_div
#print axioms Algorithms.BoruvkaMSTAlgorithm.boruvkaIter_reaches_mst

end Algorithms.BoruvkaMSTAlgorithm
