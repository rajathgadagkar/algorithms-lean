/-
  Theorem 29: Eulerian Circuit Theorem (Even-Degree Characterization)
  (Euler 1736, Hierholzer 1873)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `eulerian_necessity`: If a finite undirected multigraph `E` admits an Eulerian circuit,
     every vertex has even degree (`∀ x, deg E x % 2 = 0`).
  2. `hierholzer_cycle_extract`: In any even-degree multigraph `E`, from any vertex `s` with
     `0 < deg E s`, there exists a nonempty closed trail `T` starting and ending at `s`
     whose removal leaves a smaller multigraph `R` (`List.Perm (T ++ R) E`) that also has
     all even degrees.
  3. `closedTrail_splice`: Two closed trails sharing a vertex can be spliced into a single
     closed trail using the combined multiset of edges.
  4. `eulerian_sufficiency`: Every connected even-degree multigraph admits an Eulerian circuit.
  5. `eulerian_iff_connected_even`: Full characterization for nonempty multigraphs:
     `E` has an Eulerian circuit iff `E` is connected on its non-isolated vertices and every
     vertex has even degree.
-/

namespace Algorithms.EulerianCircuit

/-- An undirected edge between two vertices in `Nat` (self-loops allowed). -/
abbrev Edge := Nat × Nat

/-- Degree contribution of a single undirected edge `e` at vertex `x`
    (a self-loop `(x, x)` contributes `2`). -/
def edgeDeg (e : Edge) (x : Nat) : Nat :=
  (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)

/-- Degree of vertex `x` in the multigraph `E`. -/
def deg : List Edge → Nat → Nat
  | [], _ => 0
  | e :: es, x => edgeDeg e x + deg es x

/-- Every vertex in `E` has even degree. -/
def AllEvenDeg (E : List Edge) : Prop :=
  ∀ x : Nat, deg E x % 2 = 0

/-- An explicit trail from `u` to `v` traversing the exact sequence of edges `T`. -/
inductive IsTrail : Nat → Nat → List Edge → Prop where
  | nil (u : Nat) : IsTrail u u []
  | cons_fwd {u v w : Nat} {es : List Edge} :
      IsTrail v w es → IsTrail u w ((u, v) :: es)
  | cons_bwd {u v w : Nat} {es : List Edge} :
      IsTrail v w es → IsTrail u w ((v, u) :: es)

/-- An Eulerian circuit of multigraph `E` based at vertex `s` is a closed trail `T`
    whose edge list is a permutation of `E` (using every edge of `E` exactly once). -/
def IsEulerianCircuit (E : List Edge) (s : Nat) (T : List Edge) : Prop :=
  IsTrail s s T ∧ List.Perm T E

/-- Undirected adjacency in multigraph `E`. -/
def AdjE (E : List Edge) (u v : Nat) : Prop :=
  ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- Undirected reachability in multigraph `E`. -/
inductive ReachE (E : List Edge) : Nat → Nat → Prop where
  | refl (u : Nat) : ReachE E u u
  | step {u v w : Nat} : AdjE E u v → ReachE E v w → ReachE E u w

/-- `E` is connected on all vertices of positive degree. -/
def IsConnected (E : List Edge) : Prop :=
  ∀ u v : Nat, 0 < deg E u → 0 < deg E v → ReachE E u v

/-! ### Degree and Permutation Lemmas -/

theorem deg_append (E1 E2 : List Edge) (x : Nat) :
    deg (E1 ++ E2) x = deg E1 x + deg E2 x := by
  induction E1 with
  | nil => simp [deg]
  | cons e es ih => simp [deg, ih, Nat.add_assoc]

theorem deg_perm {E1 E2 : List Edge} (h : List.Perm E1 E2) (x : Nat) :
    deg E1 x = deg E2 x := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [deg, ih]
  | swap e1 e2 es => simp [deg]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem edgeDeg_pos_iff (e : Edge) (x : Nat) :
    0 < edgeDeg e x ↔ e.1 = x ∨ e.2 = x := by
  unfold edgeDeg
  by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x <;> simp [h1, h2]

theorem deg_pos_iff_exists_mem (E : List Edge) (x : Nat) :
    0 < deg E x ↔ ∃ e ∈ E, e.1 = x ∨ e.2 = x := by
  induction E with
  | nil => simp [deg]
  | cons e es ih =>
    simp only [deg]
    constructor
    · intro hpos
      by_cases he : 0 < edgeDeg e x
      · exact ⟨e, List.mem_cons_self, (edgeDeg_pos_iff e x).mp he⟩
      · have hrest : 0 < deg es x := by omega
        rcases ih.mp hrest with ⟨e', he', hinc⟩
        exact ⟨e', List.mem_cons_of_mem e he', hinc⟩
    · rintro ⟨e', he', hinc⟩
      cases List.mem_cons.mp he' with
      | inl heq =>
        subst heq
        have := (edgeDeg_pos_iff e' x).mpr hinc
        omega
      | inr hmem =>
        have := ih.mpr ⟨e', hmem, hinc⟩
        omega

/-- Extract an edge incident to `x` from `E` whenever `0 < deg E x`. -/
theorem extract_incident_edge {E : List Edge} {x : Nat} (hpos : 0 < deg E x) :
    ∃ e R, List.Perm (e :: R) E ∧ (e.1 = x ∨ e.2 = x) := by
  induction E with
  | nil => simp [deg] at hpos
  | cons e es ih =>
    simp only [deg] at hpos
    by_cases he : 0 < edgeDeg e x
    · exact ⟨e, es, List.Perm.refl _, (edgeDeg_pos_iff e x).mp he⟩
    · have hrest : 0 < deg es x := by omega
      rcases ih hrest with ⟨e', R', hperm, hinc⟩
      refine ⟨e', e :: R', ?_, hinc⟩
      exact (List.Perm.swap e e' R').trans (List.Perm.cons e hperm)

/-! ### Part 1: Necessity (Even Degrees) -/

/-- Parity invariant of any trail: `deg T x` is odd iff `x` is an odd-multiplicity endpoint. -/
theorem isTrail_deg_parity {u v : Nat} {T : List Edge} (h : IsTrail u v T) (x : Nat) :
    (deg T x + (if u = x then 1 else 0) + (if v = x then 1 else 0)) % 2 = 0 := by
  induction h with
  | nil a =>
    simp only [deg]
    by_cases ha : a = x <;> simp [ha]
  | @cons_fwd a b c es _ ih =>
    simp only [deg, edgeDeg]
    by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hc : c = x <;>
      simp [ha, hb, hc] at ih ⊢ <;> omega
  | @cons_bwd a b c es _ ih =>
    simp only [deg, edgeDeg]
    by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hc : c = x <;>
      simp [ha, hb, hc] at ih ⊢ <;> omega

/-- Every closed trail has even degree at every vertex. -/
theorem closedTrail_even_deg {s : Nat} {T : List Edge} (h : IsTrail s s T) :
    AllEvenDeg T := by
  intro x
  have hp := isTrail_deg_parity h x
  by_cases hs : s = x <;> simp [hs] at hp <;> omega

/-- **Theorem 1 (Eulerian Necessity):**
    If `E` has an Eulerian circuit, then every vertex has even degree in `E`. -/
theorem eulerian_necessity {E : List Edge} {s : Nat} {T : List Edge}
    (h : IsEulerianCircuit E s T) : AllEvenDeg E := by
  intro x
  rw [← deg_perm h.2 x]
  exact closedTrail_even_deg h.1 x

/-- Removing a closed trail from an even-degree multigraph preserves even degrees. -/
theorem remove_closedTrail_even_deg {E T R : List Edge} {s : Nat}
    (heven : AllEvenDeg E) (hperm : List.Perm (T ++ R) E) (ht : IsTrail s s T) :
    AllEvenDeg R := by
  intro x
  have hE := heven x
  have hT := closedTrail_even_deg ht x
  have hsum : deg T x + deg R x = deg E x := by
    rw [← deg_append, deg_perm hperm x]
  omega

/-! ### Part 2: Trail Operations (Append, Split, Rotate, Splice) -/

theorem IsTrail.append {u v w : Nat} {T1 T2 : List Edge}
    (h1 : IsTrail u v T1) (h2 : IsTrail v w T2) : IsTrail u w (T1 ++ T2) := by
  induction h1 with
  | nil _ => exact h2
  | cons_fwd _ ih => exact IsTrail.cons_fwd (ih h2)
  | cons_bwd _ ih => exact IsTrail.cons_bwd (ih h2)

/-- Any trail passing through a vertex `x` with `0 < deg T x` splits at `x`. -/
theorem IsTrail.split_at {u v x : Nat} {T : List Edge}
    (h : IsTrail u v T) (hpos : 0 < deg T x) :
    ∃ T1 T2, T = T1 ++ T2 ∧ IsTrail u x T1 ∧ IsTrail x v T2 := by
  induction h with
  | nil a => simp [deg] at hpos
  | @cons_fwd a b c es hrest ih =>
    by_cases ha : a = x
    · subst ha
      exact ⟨[], (a, b) :: es, rfl, IsTrail.nil a, IsTrail.cons_fwd hrest⟩
    · by_cases hb : b = x
      · subst hb
        exact ⟨[(a, b)], es, rfl, IsTrail.cons_fwd (IsTrail.nil b), hrest⟩
      · have hpos' : 0 < deg es x := by
          simp only [deg, edgeDeg, ha, hb, ↓reduceIte] at hpos
          omega
        rcases ih hpos' with ⟨T1, T2, heq, h1, h2⟩
        exact ⟨(a, b) :: T1, T2, by rw [heq]; rfl, IsTrail.cons_fwd h1, h2⟩
  | @cons_bwd a b c es hrest ih =>
    by_cases ha : a = x
    · subst ha
      exact ⟨[], (b, a) :: es, rfl, IsTrail.nil a, IsTrail.cons_bwd hrest⟩
    · by_cases hb : b = x
      · subst hb
        exact ⟨[(b, a)], es, rfl, IsTrail.cons_bwd (IsTrail.nil b), hrest⟩
      · have hpos' : 0 < deg es x := by
          simp only [deg, edgeDeg, ha, hb, ↓reduceIte] at hpos
          omega
        rcases ih hpos' with ⟨T1, T2, heq, h1, h2⟩
        exact ⟨(b, a) :: T1, T2, by rw [heq]; rfl, IsTrail.cons_bwd h1, h2⟩

/-- Rotate a closed trail `IsTrail s s T` to be based at any vertex `x` visited by `T`. -/
theorem closedTrail_rotate {s x : Nat} {T : List Edge}
    (h : IsTrail s s T) (hpos : 0 < deg T x) :
    ∃ T', IsTrail x x T' ∧ List.Perm T' T := by
  rcases h.split_at hpos with ⟨T1, T2, heq, h1, h2⟩
  refine ⟨T2 ++ T1, h2.append h1, ?_⟩
  rw [heq]
  exact List.perm_append_comm

/-- **Theorem 2 (Hierholzer Trail Splicing):**
    If closed trail `T1` (based at `s`) visits vertex `x` (`0 < deg T1 x`), and `T2` is a
    closed trail based at `x`, then splicing `T2` into `T1` at `x` yields a closed trail
    based at `s` whose edges are a permutation of `T1 ++ T2`. -/
theorem closedTrail_splice {s x : Nat} {T1 T2 : List Edge}
    (h1 : IsTrail s s T1) (hpos : 0 < deg T1 x) (h2 : IsTrail x x T2) :
    ∃ T', IsTrail s s T' ∧ List.Perm T' (T1 ++ T2) := by
  rcases h1.split_at hpos with ⟨A, B, heq, hA, hB⟩
  refine ⟨A ++ T2 ++ B, (hA.append h2).append hB, ?_⟩
  rw [heq]
  have hp1 : List.Perm (T2 ++ B) (B ++ T2) := List.perm_append_comm
  have hp2 : List.Perm (A ++ (T2 ++ B)) (A ++ (B ++ T2)) := List.Perm.append_left A hp1
  simpa [List.append_assoc] using hp2

/-! ### Part 3: Hierholzer's Cycle Extraction Lemma -/

/-- Auxiliary greedy extension: any nonempty open/closed trail `T` from `s` to `u` inside an
    even-degree multigraph `E` (`List.Perm (T ++ R) E`) can be extended using edges of `R`
    until it closes at `s`. -/
theorem extend_to_closed_aux (n : Nat) :
    ∀ {E T R : List Edge} {s u : Nat},
      R.length ≤ n →
      AllEvenDeg E →
      List.Perm (T ++ R) E →
      T ≠ [] →
      IsTrail s u T →
      ∃ T' R', List.Perm (T' ++ R') E ∧ T' ≠ [] ∧ IsTrail s s T' := by
  induction n with
  | zero =>
    intro E T R s u hlen heven hperm hne ht
    have hRnil : R = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hRnil
    have hu : u = s := by
      by_cases hus : u = s
      · exact hus
      · have hp := isTrail_deg_parity ht u
        have hE := heven u
        have hTE : deg T u = deg E u := by
          have h1 := deg_perm hperm u
          simpa [List.append_nil] using h1
        simp only [Ne.symm hus, ↓reduceIte] at hp
        omega
    subst hu
    exact ⟨T, [], hperm, hne, ht⟩
  | succ n ih =>
    intro E T R s u hlen heven hperm hne ht
    by_cases hus : u = s
    · subst hus
      exact ⟨T, R, hperm, hne, ht⟩
    · have hp := isTrail_deg_parity ht u
      have hE := heven u
      have hsum : deg T u + deg R u = deg E u := by
        rw [← deg_append, deg_perm hperm u]
      have hRpos : 0 < deg R u := by
        have hsne : s ≠ u := Ne.symm hus
        simp only [hsne, ↓reduceIte] at hp
        omega
      rcases extract_incident_edge hRpos with ⟨e, R', hRperm, hinc⟩
      have hlen' : R'.length ≤ n := by
        have h1 := hRperm.length_eq
        simp only [List.length_cons] at h1
        omega
      have hperm' : List.Perm ((T ++ [e]) ++ R') E := by
        have h1 : List.Perm (T ++ (e :: R')) (T ++ R) := List.Perm.append_left T hRperm
        have h2 : (T ++ [e]) ++ R' = T ++ (e :: R') := by simp [List.append_assoc]
        rw [h2]
        exact h1.trans hperm
      have hne' : T ++ [e] ≠ [] := by simp
      cases hinc with
      | inl he1 =>
        have hstep : IsTrail u e.2 [e] := by
          have heq : e = (u, e.2) := Prod.ext he1 rfl
          rw [heq]
          exact IsTrail.cons_fwd (IsTrail.nil e.2)
        exact ih hlen' heven hperm' hne' (ht.append hstep)
      | inr he2 =>
        have hstep : IsTrail u e.1 [e] := by
          have heq : e = (e.1, u) := Prod.ext rfl he2
          rw [heq]
          exact IsTrail.cons_bwd (IsTrail.nil e.1)
        exact ih hlen' heven hperm' hne' (ht.append hstep)

/-- **Theorem 3 (Hierholzer Cycle Extraction):**
    In any even-degree multigraph `E`, from any vertex `s` with `0 < deg E s`, there exists
    a nonempty closed trail `T` based at `s` and a remainder `R` with `List.Perm (T ++ R) E`
    and `AllEvenDeg R`. -/
theorem hierholzer_cycle_extract {E : List Edge} {s : Nat}
    (heven : AllEvenDeg E) (hpos : 0 < deg E s) :
    ∃ T R, List.Perm (T ++ R) E ∧ T ≠ [] ∧ IsTrail s s T ∧ AllEvenDeg R := by
  rcases extract_incident_edge hpos with ⟨e, R0, hperm0, hinc⟩
  have hperm : List.Perm ([e] ++ R0) E := hperm0
  have hne : ([e] : List Edge) ≠ [] := by simp
  have hres : ∃ T' R', List.Perm (T' ++ R') E ∧ T' ≠ [] ∧ IsTrail s s T' := by
    cases hinc with
    | inl he1 =>
      have hstep : IsTrail s e.2 [e] := by
        have heq : e = (s, e.2) := Prod.ext he1 rfl
        rw [heq]
        exact IsTrail.cons_fwd (IsTrail.nil e.2)
      exact extend_to_closed_aux R0.length (Nat.le_refl _) heven hperm hne hstep
    | inr he2 =>
      have hstep : IsTrail s e.1 [e] := by
        have heq : e = (e.1, s) := Prod.ext rfl he2
        rw [heq]
        exact IsTrail.cons_bwd (IsTrail.nil e.1)
      exact extend_to_closed_aux R0.length (Nat.le_refl _) heven hperm hne hstep
  rcases hres with ⟨T', R', hperm', hne', ht'⟩
  exact ⟨T', R', hperm', hne', ht', remove_closedTrail_even_deg heven hperm' ht'⟩

/-! ### Part 4: Sufficiency & Full Eulerian Characterization -/

/-- Along any path in `E` (where `List.Perm (T ++ R) E`) from a vertex with `0 < deg T a`
    to a vertex with `0 < deg R b`, there exists a vertex `x` incident to both `T` and `R`. -/
theorem exists_bridge_vertex {E T R : List Edge} {a b : Nat}
    (hperm : List.Perm (T ++ R) E) (hreach : ReachE E a b)
    (ha : 0 < deg T a) (hb : 0 < deg R b) :
    ∃ x, 0 < deg T x ∧ 0 < deg R x := by
  induction hreach with
  | refl u => exact ⟨u, ha, hb⟩
  | @step u v w hadj _ ih =>
    rcases hadj with ⟨e, heE, hdir⟩
    have heTR : e ∈ T ++ R := (hperm.mem_iff).mpr heE
    cases List.mem_append.mp heTR with
    | inl heT =>
      have hvT : 0 < deg T v := by
        apply (deg_pos_iff_exists_mem T v).mpr
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨e, heT, Or.inr h2⟩
        · exact ⟨e, heT, Or.inl h1⟩
      exact ih hvT hb
    | inr heR =>
      have huR : 0 < deg R u := by
        apply (deg_pos_iff_exists_mem R u).mpr
        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨e, heR, Or.inl h1⟩
        · exact ⟨e, heR, Or.inr h2⟩
      exact ⟨u, ha, huR⟩

/-- Iterative Hierholzer splicing: absorb all remaining edges `R` into the closed trail `T`. -/
theorem hierholzer_absorb (n : Nat) :
    ∀ {E T R : List Edge} {s : Nat},
      R.length ≤ n →
      AllEvenDeg E →
      IsConnected E →
      List.Perm (T ++ R) E →
      IsTrail s s T →
      0 < deg T s →
      ∃ T', IsEulerianCircuit E s T' := by
  induction n with
  | zero =>
    intro E T R s hlen _ _ hperm ht _
    have hRnil : R = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hRnil
    exact ⟨T, ht, by simpa using hperm⟩
  | succ n ih =>
    intro E T R s hlen heven hconn hperm ht hTs
    cases R with
    | nil =>
      exact ⟨T, ht, by simpa using hperm⟩
    | cons e0 es =>
      have he0R : 0 < deg (e0 :: es) e0.1 := by
        simp only [deg, edgeDeg, ↓reduceIte]
        omega
      have hsE : 0 < deg E s := by
        rw [← deg_perm hperm s, deg_append]
        omega
      have he0E : 0 < deg E e0.1 := by
        rw [← deg_perm hperm e0.1, deg_append]
        omega
      have hreach : ReachE E s e0.1 := hconn s e0.1 hsE he0E
      rcases exists_bridge_vertex hperm hreach hTs he0R with ⟨x, hxT, hxR⟩
      have hReven : AllEvenDeg (e0 :: es) := remove_closedTrail_even_deg heven hperm ht
      rcases hierholzer_cycle_extract hReven hxR with ⟨C, R', hCRperm, hCne, hCtrail, _⟩
      rcases closedTrail_splice ht hxT hCtrail with ⟨T', hT'trail, hT'perm⟩
      have hperm' : List.Perm (T' ++ R') E := by
        have h1 : List.Perm (T' ++ R') ((T ++ C) ++ R') := List.Perm.append_right R' hT'perm
        have h2 : (T ++ C) ++ R' = T ++ (C ++ R') := List.append_assoc T C R'
        have h3 : List.Perm (T ++ (C ++ R')) (T ++ (e0 :: es)) := List.Perm.append_left T hCRperm
        rw [h2] at h1
        exact (h1.trans h3).trans hperm
      have hlen' : R'.length ≤ n := by
        have hlenEq := hCRperm.length_eq
        rw [List.length_append] at hlenEq
        have hCpos : 0 < C.length := by
          cases C with
          | nil => exact False.elim (hCne rfl)
          | cons _ _ => simp
        simp only [List.length_cons] at hlen hlenEq
        omega
      have hT's : 0 < deg T' s := by
        rw [deg_perm hT'perm s, deg_append]
        omega
      exact ih hlen' heven hconn hperm' hT'trail hT's

/-- **Theorem 4 (Euler–Hierholzer Sufficiency):**
    Every connected even-degree multigraph `E` with a vertex `s` of positive degree admits
    an Eulerian circuit based at `s`. -/
theorem eulerian_sufficiency {E : List Edge} {s : Nat}
    (heven : AllEvenDeg E) (hconn : IsConnected E) (hs : 0 < deg E s) :
    ∃ T, IsEulerianCircuit E s T := by
  rcases hierholzer_cycle_extract heven hs with ⟨T0, R0, hperm, hne, ht, _⟩
  have hT0s : 0 < deg T0 s := by
    cases ht with
    | nil _ => exact False.elim (hne rfl)
    | cons_fwd _ => simp [deg, edgeDeg]; omega
    | cons_bwd _ => simp [deg, edgeDeg]; omega
  exact hierholzer_absorb R0.length (Nat.le_refl _) heven hconn hperm ht hT0s

/-- Any two vertices visited by a closed trail are connected in that trail. -/
theorem isTrail_reach_of_pos {u v x : Nat} {T : List Edge}
    (h : IsTrail u v T) (hpos : 0 < deg T x) : ReachE T u x := by
  induction h with
  | nil a => simp [deg] at hpos
  | @cons_fwd a b c es hrest ih =>
    by_cases ha : a = x
    · subst ha; exact ReachE.refl a
    · have hadj : AdjE ((a, b) :: es) a b :=
        ⟨(a, b), List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
      by_cases hb : b = x
      · subst hb; exact ReachE.step hadj (ReachE.refl b)
      · have hpos' : 0 < deg es x := by
          simp only [deg, edgeDeg, ha, hb, ↓reduceIte] at hpos
          omega
        have hr : ReachE es b x := ih hpos'
        have lift : ∀ {p q}, ReachE es p q → ReachE ((a, b) :: es) p q := by
          intro p q h1
          induction h1 with
          | refl z => exact ReachE.refl z
          | step hstep _ ih1 =>
            rcases hstep with ⟨e, he, hd⟩
            exact ReachE.step ⟨e, List.mem_cons_of_mem _ he, hd⟩ ih1
        exact ReachE.step hadj (lift hr)
  | @cons_bwd a b c es hrest ih =>
    by_cases ha : a = x
    · subst ha; exact ReachE.refl a
    · have hadj : AdjE ((b, a) :: es) a b :=
        ⟨(b, a), List.mem_cons_self, Or.inr ⟨rfl, rfl⟩⟩
      by_cases hb : b = x
      · subst hb; exact ReachE.step hadj (ReachE.refl b)
      · have hpos' : 0 < deg es x := by
          simp only [deg, edgeDeg, ha, hb, ↓reduceIte] at hpos
          omega
        have hr : ReachE es b x := ih hpos'
        have lift : ∀ {p q}, ReachE es p q → ReachE ((b, a) :: es) p q := by
          intro p q h1
          induction h1 with
          | refl z => exact ReachE.refl z
          | step hstep _ ih1 =>
            rcases hstep with ⟨e, he, hd⟩
            exact ReachE.step ⟨e, List.mem_cons_of_mem _ he, hd⟩ ih1
        exact ReachE.step hadj (lift hr)

theorem ReachE.symm {E : List Edge} {u v : Nat} (h : ReachE E u v) : ReachE E v u := by
  induction h with
  | refl a => exact ReachE.refl a
  | @step a b c hadj _ ih =>
    have hba : AdjE E b a := by
      rcases hadj with ⟨e, he, hdir⟩
      exact ⟨e, he, hdir.symm⟩
    have append : ∀ {p q r}, ReachE E p q → ReachE E q r → ReachE E p r := by
      intro p q r h1 h2
      induction h1 with
      | refl _ => exact h2
      | step hs _ ih1 => exact ReachE.step hs (ih1 h2)
    exact append ih (ReachE.step hba (ReachE.refl a))

theorem ReachE.trans {E : List Edge} {u v w : Nat}
    (h1 : ReachE E u v) (h2 : ReachE E v w) : ReachE E u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact ReachE.step hs (ih h2)

theorem ReachE.of_perm {E1 E2 : List Edge} (hperm : List.Perm E1 E2) {u v : Nat}
    (h : ReachE E1 u v) : ReachE E2 u v := by
  induction h with
  | refl a => exact ReachE.refl a
  | step hadj _ ih =>
    rcases hadj with ⟨e, he, hdir⟩
    exact ReachE.step ⟨e, (hperm.mem_iff).mp he, hdir⟩ ih

/-- **Theorem 5 (Full Euler–Hierholzer Characterization):**
    For any multigraph `E` and vertex `s` with `0 < deg E s`, `E` admits an Eulerian circuit
    based at `s` if and only if `E` is connected and every vertex has even degree. -/
theorem eulerian_iff_connected_even {E : List Edge} {s : Nat} (hs : 0 < deg E s) :
    (∃ T, IsEulerianCircuit E s T) ↔ (AllEvenDeg E ∧ IsConnected E) := by
  constructor
  · rintro ⟨T, hEul⟩
    refine ⟨eulerian_necessity hEul, ?_⟩
    intro u v hu hv
    have huT : 0 < deg T u := by rw [deg_perm hEul.2 u]; exact hu
    have hvT : 0 < deg T v := by rw [deg_perm hEul.2 v]; exact hv
    have hsu : ReachE E s u := (isTrail_reach_of_pos hEul.1 huT).of_perm hEul.2
    have hsv : ReachE E s v := (isTrail_reach_of_pos hEul.1 hvT).of_perm hEul.2
    exact hsu.symm.trans hsv
  · rintro ⟨heven, hconn⟩
    exact eulerian_sufficiency heven hconn hs

end Algorithms.EulerianCircuit

#print axioms Algorithms.EulerianCircuit.eulerian_necessity
#print axioms Algorithms.EulerianCircuit.closedTrail_splice
#print axioms Algorithms.EulerianCircuit.hierholzer_cycle_extract
#print axioms Algorithms.EulerianCircuit.eulerian_sufficiency
#print axioms Algorithms.EulerianCircuit.eulerian_iff_connected_even
