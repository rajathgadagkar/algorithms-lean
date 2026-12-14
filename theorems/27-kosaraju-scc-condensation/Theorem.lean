/-
  Theorem 27: Strongly Connected Components & DAG Condensation
  (Tarjan 1972, Kosaraju 1978, Sharir 1981)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `sameSCC_equivalence`: Mutual reachability `SameSCC G` is an equivalence relation on `Fin n`,
     inducing the quotient type `SCC G` of strongly connected components.
  2. `transpose_reach_iff` & `transpose_sameSCC_iff`: Reversing all edges (`G.transpose`) reverses
     reachability and preserves strongly connected components identically.
  3. `condReach_iff_reach`: Reachability in the condensation graph on `SCC G` corresponds exactly
     to reachability in `G`.
  4. `condensation_acyclic` & `condensation_no_cycle`: The condensation graph is a DAG —
     reachability on `SCC G` is antisymmetric, so no directed edge `C₁ → C₂` can be completed
     to a directed cycle `C₂ ⇝ C₁`.
  5. `kosaraju_source_scc_transpose_reach`: For any vertex `u` in a source SCC of `G`
     (a sink SCC of `Gᵀ`), the vertices reachable from `u` in `Gᵀ` are precisely `u`'s SCC.
-/

namespace Algorithms.KosarajuSCC

/-- A directed graph on vertex set `Fin n`. -/
structure DiGraph (n : Nat) where
  adj : Fin n → Fin n → Prop

/-- The transpose (edge-reversed) directed graph `Gᵀ`. -/
def DiGraph.transpose {n : Nat} (G : DiGraph n) : DiGraph n where
  adj u v := G.adj v u

/-- Directed reachability (reflexive-transitive closure of `G.adj`). -/
inductive Reach {n : Nat} (G : DiGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach G u u
  | step {u v w : Fin n} : G.adj u v → Reach G v w → Reach G u w

theorem Reach.single {n : Nat} {G : DiGraph n} {u v : Fin n} (h : G.adj u v) :
    Reach G u v :=
  Reach.step h (Reach.refl v)

theorem Reach.trans {n : Nat} {G : DiGraph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reach.step hadj (ih h2)

theorem Reach.snoc {n : Nat} {G : DiGraph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : G.adj v w) : Reach G u w :=
  h1.trans (Reach.single h2)

/-! ### Part 1: Strong Connectivity Equivalence Relation -/

/-- Two vertices belong to the same strongly connected component iff they are mutually reachable. -/
def SameSCC {n : Nat} (G : DiGraph n) (u v : Fin n) : Prop :=
  Reach G u v ∧ Reach G v u

theorem sameSCC_refl {n : Nat} (G : DiGraph n) (u : Fin n) : SameSCC G u u :=
  ⟨Reach.refl u, Reach.refl u⟩

theorem sameSCC_symm {n : Nat} {G : DiGraph n} {u v : Fin n} (h : SameSCC G u v) :
    SameSCC G v u :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans {n : Nat} {G : DiGraph n} {u v w : Fin n}
    (h1 : SameSCC G u v) (h2 : SameSCC G v w) : SameSCC G u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- **Theorem 1:** `SameSCC G` is an equivalence relation on `Fin n`. -/
theorem sameSCC_equivalence {n : Nat} (G : DiGraph n) : Equivalence (SameSCC G) where
  refl := sameSCC_refl G
  symm := sameSCC_symm
  trans := sameSCC_trans

/-- Setoid of strong connectivity on `Fin n`. -/
def sccSetoid {n : Nat} (G : DiGraph n) : Setoid (Fin n) where
  r := SameSCC G
  iseqv := sameSCC_equivalence G

/-- The type of strongly connected components of `G`, as the quotient `Fin n / SameSCC G`. -/
def SCC {n : Nat} (G : DiGraph n) : Type :=
  Quotient (sccSetoid G)

/-- Canonical projection mapping a vertex `u : Fin n` to its SCC. -/
def sccOf {n : Nat} (G : DiGraph n) (u : Fin n) : SCC G :=
  Quotient.mk (sccSetoid G) u

theorem sccOf_eq_iff {n : Nat} (G : DiGraph n) (u v : Fin n) :
    sccOf G u = sccOf G v ↔ SameSCC G u v :=
  ⟨fun h => Quotient.exact (s := sccSetoid G) h, fun h => Quotient.sound (s := sccSetoid G) h⟩

/-! ### Part 2: Transpose Invariance -/

/-- **Theorem 2a:** Reachability in the transpose graph `Gᵀ` is the exact reverse of
    reachability in `G`. -/
theorem transpose_reach_iff {n : Nat} (G : DiGraph n) (u v : Fin n) :
    Reach G.transpose u v ↔ Reach G v u := by
  constructor
  · intro h
    induction h with
    | refl x => exact Reach.refl x
    | step hadj _ ih => exact ih.snoc hadj
  · intro h
    induction h with
    | refl x => exact Reach.refl x
    | step hadj _ ih => exact ih.snoc hadj

/-- **Theorem 2b (Transpose Invariance):** `G` and `Gᵀ` have the exact same strongly connected
    components. -/
theorem transpose_sameSCC_iff {n : Nat} (G : DiGraph n) (u v : Fin n) :
    SameSCC G u v ↔ SameSCC G.transpose u v := by
  unfold SameSCC
  rw [transpose_reach_iff, transpose_reach_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-! ### Part 3: Condensation Graph & Acyclicity (DAG Property) -/

/-- Directed edge in the condensation graph between two distinct SCCs. -/
def CondEdge {n : Nat} (G : DiGraph n) (C1 C2 : SCC G) : Prop :=
  C1 ≠ C2 ∧ ∃ u v : Fin n, sccOf G u = C1 ∧ sccOf G v = C2 ∧ G.adj u v

/-- Directed reachability in the condensation graph on `SCC G`. -/
inductive CondReach {n : Nat} (G : DiGraph n) : SCC G → SCC G → Prop where
  | refl (C : SCC G) : CondReach G C C
  | step {C1 C2 C3 : SCC G} : CondEdge G C1 C2 → CondReach G C2 C3 → CondReach G C1 C3

theorem CondReach.trans {n : Nat} {G : DiGraph n} {C1 C2 C3 : SCC G}
    (h1 : CondReach G C1 C2) (h2 : CondReach G C2 C3) : CondReach G C1 C3 := by
  induction h1 with
  | refl _ => exact h2
  | step hedge _ ih => exact CondReach.step hedge (ih h2)

/-- Every condensation edge lifts to directed reachability between any representatives. -/
theorem condEdge_lifts {n : Nat} {G : DiGraph n} {u v : Fin n}
    (h : CondEdge G (sccOf G u) (sccOf G v)) : Reach G u v := by
  rcases h with ⟨_, u', v', hu, hv, hadj⟩
  have hsu : SameSCC G u' u := (sccOf_eq_iff G u' u).mp hu
  have hsv : SameSCC G v' v := (sccOf_eq_iff G v' v).mp hv
  exact hsu.2.trans ((Reach.single hadj).trans hsv.1)

/-- **Theorem 3a (Reachability Lifting & Projection):**
    Reachability in the condensation graph coincides with reachability in `G`. -/
theorem condReach_iff_reach {n : Nat} (G : DiGraph n) (u v : Fin n) :
    CondReach G (sccOf G u) (sccOf G v) ↔ Reach G u v := by
  constructor
  · intro h
    have aux : ∀ C1 C2, CondReach G C1 C2 →
        ∀ a b : Fin n, sccOf G a = C1 → sccOf G b = C2 → Reach G a b := by
      intro C1 C2 hcr
      induction hcr with
      | refl C =>
        intro a b ha hb
        have heq : sccOf G a = sccOf G b := ha.trans hb.symm
        exact ((sccOf_eq_iff G a b).mp heq).1
      | @step C1 C2 C3 hedge _ ih =>
        intro a b ha hb
        rcases hedge with ⟨_, x, y, hx, hy, hadj⟩
        have hax : Reach G a x := ((sccOf_eq_iff G a x).mp (ha.trans hx.symm)).1
        have hyb : Reach G y b := ih y b hy hb
        exact hax.trans ((Reach.single hadj).trans hyb)
    exact aux (sccOf G u) (sccOf G v) h u v rfl rfl
  · intro h
    induction h with
    | refl x => exact CondReach.refl (sccOf G x)
    | @step x y z hadj _ ih =>
      by_cases hxy : sccOf G x = sccOf G y
      · rw [hxy]; exact ih
      · exact CondReach.step ⟨hxy, x, y, rfl, rfl, hadj⟩ ih

/-- **Theorem 3b (Condensation Antisymmetry / Acyclicity):**
    If two SCCs are mutually reachable in the condensation graph, they are the same SCC. -/
theorem condensation_acyclic {n : Nat} (G : DiGraph n) (C1 C2 : SCC G)
    (h12 : CondReach G C1 C2) (h21 : CondReach G C2 C1) : C1 = C2 := by
  refine Quotient.inductionOn₂ C1 C2 ?_ h12 h21
  intro u v huv hvu
  have hru : Reach G u v := (condReach_iff_reach G u v).mp huv
  have hrv : Reach G v u := (condReach_iff_reach G v u).mp hvu
  exact (sccOf_eq_iff G u v).mpr ⟨hru, hrv⟩

/-- **Theorem 3c (No Non-Trivial Directed Cycles in Condensation):**
    No directed edge `C1 → C2` in the condensation graph can be closed by a directed path
    `C2 ⇝ C1`. -/
theorem condensation_no_cycle {n : Nat} (G : DiGraph n) (C1 C2 : SCC G)
    (hedge : CondEdge G C1 C2) : ¬ CondReach G C2 C1 := by
  intro hback
  have h12 : CondReach G C1 C2 := CondReach.step hedge (CondReach.refl C2)
  exact hedge.1 (condensation_acyclic G C1 C2 h12 hback)

/-- **Theorem 3d (Cycle Collapse):**
    If `u ⇝ w ⇝ v` and `v ⇝ u`, then `u`, `w`, and `v` all lie in the same SCC. -/
theorem condensation_cycle_collapse {n : Nat} (G : DiGraph n) {u w v : Fin n}
    (huw : Reach G u w) (hwv : Reach G w v) (hvu : Reach G v u) :
    SameSCC G u w ∧ SameSCC G w v ∧ SameSCC G u v :=
  ⟨⟨huw, hwv.trans hvu⟩, ⟨hwv, hvu.trans huw⟩, ⟨huw.trans hwv, hvu⟩⟩

/-! ### Part 4: Kosaraju's Source/Sink SCC Extraction Property -/

/-- A component `C` is a *sink SCC* of `G` if it has no outgoing condensation edges. -/
def IsSinkSCC {n : Nat} (G : DiGraph n) (C : SCC G) : Prop :=
  ∀ C', ¬ CondEdge G C C'

/-- A component `C` is a *source SCC* of `G` if it has no incoming condensation edges. -/
def IsSourceSCC {n : Nat} (G : DiGraph n) (C : SCC G) : Prop :=
  ∀ C', ¬ CondEdge G C' C

/-- In a sink SCC of `G`, reachability from any vertex `u` stays entirely within `u`'s SCC. -/
theorem sink_scc_reach_iff {n : Nat} (G : DiGraph n) {u : Fin n}
    (hsink : IsSinkSCC G (sccOf G u)) (v : Fin n) :
    Reach G u v ↔ SameSCC G u v := by
  constructor
  · intro hreach
    have hcr : CondReach G (sccOf G u) (sccOf G v) := (condReach_iff_reach G u v).mpr hreach
    have aux : ∀ C1 C2, CondReach G C1 C2 → IsSinkSCC G C1 → C1 = C2 := by
      intro C1 C2 h hsnk
      cases h with
      | refl _ => rfl
      | step hedge _ => exact False.elim (hsnk _ hedge)
    exact (sccOf_eq_iff G u v).mp (aux _ _ hcr hsink)
  · intro hsame
    exact hsame.1

/-- **Theorem 4 (Kosaraju Second-Pass Extraction Lemma):**
    If `u` belongs to a source SCC of `G`, then the vertices reachable from `u` in the
    transpose graph `Gᵀ` are **precisely** the vertices in `u`'s SCC. -/
theorem kosaraju_source_scc_transpose_reach {n : Nat} (G : DiGraph n) {u : Fin n}
    (hsrc : IsSourceSCC G (sccOf G u)) (v : Fin n) :
    Reach G.transpose u v ↔ SameSCC G u v := by
  rw [transpose_reach_iff]
  constructor
  · intro hvu
    have hcr : CondReach G (sccOf G v) (sccOf G u) := (condReach_iff_reach G v u).mpr hvu
    have aux : ∀ C1 C2, CondReach G C1 C2 → IsSourceSCC G C2 → C1 = C2 := by
      intro C1 C2 h
      induction h with
      | refl _ => intro _; rfl
      | @step Ca Cb Cc hedge hrest ih =>
        intro hsrcC
        have hbc : Cb = Cc := ih hsrcC
        rw [hbc] at hedge
        exact False.elim (hsrcC Ca hedge)
    have heq : sccOf G v = sccOf G u := aux _ _ hcr hsrc
    exact sameSCC_symm ((sccOf_eq_iff G v u).mp heq)
  · intro hsame
    exact hsame.2

end Algorithms.KosarajuSCC

#print axioms Algorithms.KosarajuSCC.sameSCC_equivalence
#print axioms Algorithms.KosarajuSCC.transpose_reach_iff
#print axioms Algorithms.KosarajuSCC.transpose_sameSCC_iff
#print axioms Algorithms.KosarajuSCC.condReach_iff_reach
#print axioms Algorithms.KosarajuSCC.condensation_acyclic
#print axioms Algorithms.KosarajuSCC.condensation_no_cycle
#print axioms Algorithms.KosarajuSCC.kosaraju_source_scc_transpose_reach
