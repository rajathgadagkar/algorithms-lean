/-
  Theorem 57: Johnson's All-Pairs Shortest Paths — Potential Reweighting Invariance
  (Johnson 1977)

  Formalizes weighted directed graphs on `Fin n` with integer edge weights,
  directed walks, vertex potentials `h : Fin n -> Int`, reweighted graphs
  `w'(u, v) = w(u, v) + h(u) - h(v)`, the telescoping walk-weight identity,
  shortest-path preservation, cycle-weight invariance, and non-negativity
  from Bellman-Ford triangle-inequality potentials.

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.JohnsonReweightingAPSP

/-- A weighted directed graph on `n` vertices with `Int` edge weights. -/
structure WDiGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  weight : Fin n → Fin n → Int

/-- Directed walks in a graph with adjacency relation `adj`. -/
inductive Walk {n : Nat} (adj : Fin n → Fin n → Prop) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk adj u u
  | cons {u v w : Fin n} : adj u v → Walk adj v w → Walk adj u w

/-- Total weight of a walk under edge-weight function `w`. -/
def walkWeight {n : Nat} {adj : Fin n → Fin n → Prop}
    (w : Fin n → Fin n → Int) : {u v : Fin n} → Walk adj u v → Int
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => w u v + walkWeight w rest

/-- Reweighted edge-weight function induced by vertex potential `h`. -/
def reweightFn {n : Nat} (w : Fin n → Fin n → Int) (h : Fin n → Int) (u v : Fin n) : Int :=
  w u v + h u - h v

/-- Johnson's potential-reweighted graph preserving the edge set. -/
def reweight {n : Nat} (G : WDiGraph n) (h : Fin n → Int) : WDiGraph n where
  adj := G.adj
  weight := reweightFn G.weight h

/-- A walk `p` from `u` to `v` is a minimum-weight `u-v` walk in `G`. -/
def IsShortestWalk {n : Nat} (G : WDiGraph n) {u v : Fin n} (p : Walk G.adj u v) : Prop :=
  ∀ q : Walk G.adj u v, walkWeight G.weight p ≤ walkWeight G.weight q

/--
  A vertex potential `h` satisfies the triangle inequality (as produced by
  Bellman-Ford from a super-source with zero-weight edges to all vertices).
-/
def IsValidPotential {n : Nat} (G : WDiGraph n) (h : Fin n → Int) : Prop :=
  ∀ u v, G.adj u v → h v ≤ h u + G.weight u v

/--
  **Theorem 1 (Telescoping Walk-Weight Identity):**
  For every directed walk `p` from `u` to `v` and any vertex potential `h`,
  `walkWeight w' p = walkWeight w p + h u - h v`.
-/
theorem walkWeight_reweight {n : Nat} (G : WDiGraph n) (h : Fin n → Int)
    {u v : Fin n} (p : Walk G.adj u v) :
    walkWeight (reweight G h).weight p = walkWeight G.weight p + h u - h v := by
  induction p with
  | nil u =>
    simp [walkWeight]
  | @cons u v w _ rest ih =>
    simp only [walkWeight, reweight, reweightFn] at ih ⊢
    omega

/--
  **Corollary (Cycle-Weight Invariance):**
  Potential reweighting leaves the weight of every closed walk unchanged.
-/
theorem cycle_weight_invariant {n : Nat} (G : WDiGraph n) (h : Fin n → Int)
    {u : Fin n} (c : Walk G.adj u u) :
    walkWeight (reweight G h).weight c = walkWeight G.weight c := by
  have ht := walkWeight_reweight G h c
  omega

/--
  **Theorem 2 (Shortest-Path Preservation):**
  A walk `p` from `u` to `v` is a minimum-weight `u-v` walk under `G` if and only if
  it is a minimum-weight `u-v` walk under `reweight G h`.
-/
theorem isShortestWalk_reweight_iff {n : Nat} (G : WDiGraph n) (h : Fin n → Int)
    {u v : Fin n} (p : Walk G.adj u v) :
    IsShortestWalk G p ↔ IsShortestWalk (reweight G h) p := by
  constructor
  · intro hp q
    let hq : Walk G.adj u v := q
    show walkWeight (reweight G h).weight p ≤ walkWeight (reweight G h).weight hq
    rw [walkWeight_reweight G h p, walkWeight_reweight G h hq]
    have hle := hp hq
    omega
  · intro hp' q
    have hle : walkWeight (reweight G h).weight p ≤ walkWeight (reweight G h).weight q := hp' q
    rw [walkWeight_reweight G h p, walkWeight_reweight G h q] at hle
    omega

/--
  **Theorem 3 (Non-Negativity from Triangle-Inequality Potentials):**
  Whenever `h` satisfies `h v ≤ h u + w(u, v)` for every edge `(u, v)` in `G`,
  every edge has non-negative weight in `reweight G h`.
-/
theorem reweight_nonneg_of_potential {n : Nat} (G : WDiGraph n) (h : Fin n → Int)
    (hpot : IsValidPotential G h) :
    ∀ u v, G.adj u v → 0 ≤ (reweight G h).weight u v := by
  intro u v huv
  have htri := hpot u v huv
  simp only [reweight, reweightFn]
  omega

/-- Characterization: reweighted edges are all non-negative iff `h` is a valid potential. -/
theorem reweight_nonneg_iff_potential {n : Nat} (G : WDiGraph n) (h : Fin n → Int) :
    (∀ u v, G.adj u v → 0 ≤ (reweight G h).weight u v) ↔ IsValidPotential G h := by
  constructor
  · intro hnn u v huv
    have h0 := hnn u v huv
    simp only [reweight, reweightFn] at h0
    omega
  · exact reweight_nonneg_of_potential G h

/-- If all edge weights are non-negative, every walk has non-negative weight. -/
theorem walkWeight_nonneg {n : Nat} {G : WDiGraph n}
    (hnn : ∀ u v, G.adj u v → 0 ≤ G.weight u v)
    {u v : Fin n} (p : Walk G.adj u v) :
    0 ≤ walkWeight G.weight p := by
  induction p with
  | nil _ =>
    simp [walkWeight]
  | @cons u v w huv rest ih =>
    simp only [walkWeight]
    have he := hnn u v huv
    omega

/--
  **Corollary (No Negative Cycles from Valid Potential):**
  If `G` admits a valid potential `h`, then every closed walk in `G` has
  non-negative weight.
-/
theorem no_neg_cycle_of_potential {n : Nat} (G : WDiGraph n) (h : Fin n → Int)
    (hpot : IsValidPotential G h) {u : Fin n} (c : Walk G.adj u u) :
    0 ≤ walkWeight G.weight c := by
  rw [← cycle_weight_invariant G h c]
  exact walkWeight_nonneg (G := reweight G h) (reweight_nonneg_of_potential G h hpot) c

#print axioms Algorithms.JohnsonReweightingAPSP.walkWeight_reweight
#print axioms Algorithms.JohnsonReweightingAPSP.cycle_weight_invariant
#print axioms Algorithms.JohnsonReweightingAPSP.isShortestWalk_reweight_iff
#print axioms Algorithms.JohnsonReweightingAPSP.reweight_nonneg_of_potential
#print axioms Algorithms.JohnsonReweightingAPSP.reweight_nonneg_iff_potential
#print axioms Algorithms.JohnsonReweightingAPSP.no_neg_cycle_of_potential

end Algorithms.JohnsonReweightingAPSP
