/-
  Theorem 28: Bipartite Graph Characterization (2-Colorability ↔ No Odd Cycle)
  (König 1936)

  Pure Lean 4 formalization with zero external dependencies.

  Main results:
  1. `twoColorable_no_odd_closed_walk`: Any 2-colorable undirected graph has no odd-length
     closed walk (every closed walk has even length).
  2. `bfsDist_spec`: For every connected pair `(s, v)`, `bfsDist G s v` is the exact
     shortest-walk (BFS) distance from `s` to `v`.
  3. `bfsParityColor_isTwoColoring`: If `G` has no odd closed walk, then coloring each vertex
     by the parity of its BFS distance from its canonical component representative yields a
     valid 2-coloring (and adjacent vertices never share the same BFS layer).
  4. `bipartite_iff_no_odd_closed_walk`: König's full characterization:
     `TwoColorable G ↔ ¬ HasOddClosedWalk G`.
-/

namespace Algorithms.BipartiteOddCycle

/-- A finite undirected graph on vertex set `Fin n`. -/
structure UGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u

/-- A valid 2-coloring of `G` assigns opposite colors to endpoints of every edge. -/
def IsTwoColoring {n : Nat} (G : UGraph n) (c : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, G.adj u v → c u ≠ c v

/-- `G` is 2-colorable (bipartite) if it admits a valid 2-coloring. -/
def TwoColorable {n : Nat} (G : UGraph n) : Prop :=
  ∃ c : Fin n → Bool, IsTwoColoring G c

/-- Undirected walk from `u` to `v` of edge-length `k`. -/
inductive Walk {n : Nat} (G : UGraph n) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk G u u 0
  | cons {u v w : Fin n} {k : Nat} : G.adj u v → Walk G v w k → Walk G u w (k + 1)

/-- `G` contains an odd-length closed walk (equivalently, an odd cycle). -/
def HasOddClosedWalk {n : Nat} (G : UGraph n) : Prop :=
  ∃ (u : Fin n) (k : Nat), Walk G u u k ∧ k % 2 = 1

/-- Connectivity: `u` and `v` are connected by a walk of some finite length. -/
def Connected {n : Nat} (G : UGraph n) (u v : Fin n) : Prop :=
  ∃ k : Nat, Walk G u v k

/-! ### Structural properties of walks and connectivity -/

theorem Walk.single {n : Nat} {G : UGraph n} {u v : Fin n} (h : G.adj u v) :
    Walk G u v 1 :=
  Walk.cons h (Walk.nil v)

theorem Walk.append {n : Nat} {G : UGraph n} {u v w : Fin n} {k1 k2 : Nat}
    (h1 : Walk G u v k1) (h2 : Walk G v w k2) : Walk G u w (k1 + k2) := by
  induction h1 with
  | nil _ => simpa [Nat.zero_add] using h2
  | cons hadj _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hadj (ih h2)

theorem Walk.reverse {n : Nat} {G : UGraph n} {u v : Fin n} {k : Nat}
    (h : Walk G u v k) : Walk G v u k := by
  induction h with
  | nil u => exact Walk.nil u
  | @cons u v w k hadj _ ih =>
    have h1 := ih.append (Walk.single (G.symm hadj))
    exact h1

theorem connected_refl {n : Nat} (G : UGraph n) (u : Fin n) : Connected G u u :=
  ⟨0, Walk.nil u⟩

theorem connected_symm {n : Nat} {G : UGraph n} {u v : Fin n}
    (h : Connected G u v) : Connected G v u :=
  let ⟨k, w⟩ := h
  ⟨k, w.reverse⟩

theorem connected_trans {n : Nat} {G : UGraph n} {u v w : Fin n}
    (h1 : Connected G u v) (h2 : Connected G v w) : Connected G u w :=
  let ⟨k1, w1⟩ := h1
  let ⟨k2, w2⟩ := h2
  ⟨k1 + k2, w1.append w2⟩

/-! ### Part 1: Forward Direction (2-Colorable → No Odd Closed Walk) -/

/-- Along any walk of length `k`, a valid 2-coloring flips color at every step. -/
theorem coloring_walk_parity {n : Nat} {G : UGraph n} {c : Fin n → Bool}
    (hc : IsTwoColoring G c) {u v : Fin n} {k : Nat} (w : Walk G u v k) :
    c v = if k % 2 = 0 then c u else !(c u) := by
  induction w with
  | nil u => simp
  | @cons u v w k hadj _ ih =>
    have hne : c u ≠ c v := hc u v hadj
    have hcv : c v = !(c u) := by
      cases h1 : c u <;> cases h2 : c v <;> simp_all
    rw [ih, hcv]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

/-- **Theorem 1 (Necessity):** If `G` is 2-colorable, then `G` has no odd closed walk. -/
theorem twoColorable_no_odd_closed_walk {n : Nat} {G : UGraph n}
    (h2 : TwoColorable G) : ¬ HasOddClosedWalk G := by
  rcases h2 with ⟨c, hc⟩
  rintro ⟨u, k, w, hodd⟩
  have hpar := coloring_walk_parity hc w
  have hne0 : k % 2 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte] at hpar
  cases hcu : c u <;> simp [hcu] at hpar

/-! ### Part 2: Well-Ordering Helpers for Component Representatives and BFS Distance -/

/-- Well-ordering principle on `Nat`: every inhabited predicate on `Nat` has a minimum. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  suffices aux : ∀ b, (∃ k, k ≤ b ∧ P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k by
    rcases h with ⟨k, hk⟩
    exact aux k ⟨k, Nat.le_refl k, hk⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨k, hk0, hPk⟩
    have hkz : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hkz
    exact ⟨0, hPk, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    intro hex
    by_cases hle : ∃ k, k ≤ b ∧ P k
    · exact ih hle
    · rcases hex with ⟨k, hkb, hPk⟩
      have hkeq : k = b + 1 := by
        by_cases hlt : k ≤ b
        · exact False.elim (hle ⟨k, hlt, hPk⟩)
        · omega
      subst hkeq
      refine ⟨b + 1, hPk, ?_⟩
      intro j hPj
      by_cases hjb : j ≤ b
      · exact False.elim (hle ⟨j, hjb, hPj⟩)
      · omega

/-- Every inhabited predicate on `Fin n` has a unique minimum-index element. -/
theorem exists_min_fin {n : Nat} (P : Fin n → Prop) (h : ∃ x : Fin n, P x) :
    ∃ m : Fin n, P m ∧ ∀ x : Fin n, P x → m.val ≤ x.val := by
  have hexNat : ∃ k : Nat, ∃ hk : k < n, P ⟨k, hk⟩ := by
    rcases h with ⟨x, hx⟩
    exact ⟨x.val, x.isLt, hx⟩
  rcases exists_min_nat (fun k => ∃ hk : k < n, P ⟨k, hk⟩) hexNat with ⟨m, ⟨hm_lt, hPm⟩, hmin⟩
  refine ⟨⟨m, hm_lt⟩, hPm, ?_⟩
  intro x hx
  exact hmin x.val ⟨x.isLt, hx⟩

/-- Canonical representative of `v`'s connected component (minimum-index vertex connected to `v`). -/
noncomputable def compRep {n : Nat} (G : UGraph n) (v : Fin n) : Fin n :=
  Classical.choose (exists_min_fin (fun x => Connected G x v) ⟨v, connected_refl G v⟩)

theorem compRep_connected {n : Nat} (G : UGraph n) (v : Fin n) :
    Connected G (compRep G v) v :=
  (Classical.choose_spec (exists_min_fin (fun x => Connected G x v) ⟨v, connected_refl G v⟩)).1

theorem compRep_min {n : Nat} (G : UGraph n) (v x : Fin n) (h : Connected G x v) :
    (compRep G v).val ≤ x.val :=
  (Classical.choose_spec (exists_min_fin (fun y => Connected G y v) ⟨v, connected_refl G v⟩)).2 x h

/-- Any two connected vertices have the exact same canonical component representative. -/
theorem compRep_eq_of_connected {n : Nat} (G : UGraph n) {u v : Fin n}
    (h : Connected G u v) : compRep G u = compRep G v := by
  have h1 : Connected G (compRep G u) v := connected_trans (compRep_connected G u) h
  have h2 : Connected G (compRep G v) u := connected_trans (compRep_connected G v) (connected_symm h)
  have hle1 : (compRep G v).val ≤ (compRep G u).val := compRep_min G v (compRep G u) h1
  have hle2 : (compRep G u).val ≤ (compRep G v).val := compRep_min G u (compRep G v) h2
  exact Fin.ext (Nat.le_antisymm hle2 hle1)

/-- Shortest-path (BFS) distance from `s` to `v` whenever `Connected G s v`. -/
noncomputable def bfsDist {n : Nat} (G : UGraph n) (s v : Fin n)
    (h : Connected G s v) : Nat :=
  Classical.choose (exists_min_nat (fun k => Walk G s v k) h)

/-- **Theorem 2 (BFS Shortest-Path Distance Specification):**
    `bfsDist G s v h` is the exact minimum walk length from `s` to `v`. -/
theorem bfsDist_spec {n : Nat} (G : UGraph n) (s v : Fin n) (h : Connected G s v) :
    Walk G s v (bfsDist G s v h) ∧ ∀ k, Walk G s v k → bfsDist G s v h ≤ k :=
  Classical.choose_spec (exists_min_nat (fun k => Walk G s v k) h)

/-- BFS distance parity coloring: color `v` by the parity of its BFS distance from `compRep G v`. -/
noncomputable def bfsParityColor {n : Nat} (G : UGraph n) (v : Fin n) : Bool :=
  decide ((bfsDist G (compRep G v) v (compRep_connected G v)) % 2 = 1)

/-! ### Part 3: Reverse Direction (No Odd Closed Walk → 2-Colorable via BFS Parity) -/

/-- **Theorem 3 (BFS Parity Coloring Correctness):**
    If `G` has no odd closed walk, then `bfsParityColor G` is a valid 2-coloring of `G`. -/
theorem bfsParityColor_isTwoColoring {n : Nat} {G : UGraph n}
    (hno : ¬ HasOddClosedWalk G) : IsTwoColoring G (bfsParityColor G) := by
  intro u v hadj
  have hconn_uv : Connected G u v := ⟨1, Walk.single hadj⟩
  have hrep : compRep G u = compRep G v := compRep_eq_of_connected G hconn_uv
  have hu_spec := bfsDist_spec G (compRep G u) u (compRep_connected G u)
  have hv_spec := bfsDist_spec G (compRep G v) v (compRep_connected G v)
  let du := bfsDist G (compRep G u) u (compRep_connected G u)
  let dv := bfsDist G (compRep G v) v (compRep_connected G v)
  have w_rv : Walk G (compRep G u) v dv := by
    rw [hrep]
    exact hv_spec.1
  have w_closed : Walk G (compRep G u) (compRep G u) (du + 1 + dv) :=
    (hu_spec.1.append (Walk.single hadj)).append w_rv.reverse
  have heven : (du + 1 + dv) % 2 ≠ 1 := by
    intro hodd
    exact hno ⟨compRep G u, du + 1 + dv, w_closed, hodd⟩
  have hpar_ne : du % 2 ≠ dv % 2 := by omega
  unfold bfsParityColor
  change decide (du % 2 = 1) ≠ decide (dv % 2 = 1)
  by_cases hdu : du % 2 = 1
  · have hdv : dv % 2 ≠ 1 := by omega
    simp [hdu, hdv]
  · have hdv : dv % 2 = 1 := by omega
    simp [hdu, hdv]

/-- **Theorem 4 (König's Bipartite Characterization, 1936):**
    A finite undirected graph `G` is 2-colorable if and only if it contains no odd closed walk. -/
theorem bipartite_iff_no_odd_closed_walk {n : Nat} (G : UGraph n) :
    TwoColorable G ↔ ¬ HasOddClosedWalk G :=
  ⟨twoColorable_no_odd_closed_walk, fun hno => ⟨bfsParityColor G, bfsParityColor_isTwoColoring hno⟩⟩

end Algorithms.BipartiteOddCycle

#print axioms Algorithms.BipartiteOddCycle.twoColorable_no_odd_closed_walk
#print axioms Algorithms.BipartiteOddCycle.bfsDist_spec
#print axioms Algorithms.BipartiteOddCycle.bfsParityColor_isTwoColoring
#print axioms Algorithms.BipartiteOddCycle.bipartite_iff_no_odd_closed_walk
