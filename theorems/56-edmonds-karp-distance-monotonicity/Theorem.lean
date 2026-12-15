/-
  Theorem 56: Edmonds-Karp Algorithm — Shortest Augmenting Path Distance Monotonicity
  (Dinic 1970; Edmonds & Karp 1972)

  Formalizes residual directed graphs on `Fin n`, unweighted shortest-path
  distances from a source `s`, shortest-path augmentation steps, multi-step
  distance monotonicity, and the critical-edge distance jump (>= +2).

  Pure Lean 4 (v4.36.0), zero imports, zero sorry, zero custom axioms.
-/

namespace Algorithms.EdmondsKarpDistanceMonotonicity

/-- A directed residual graph on `n` vertices. -/
structure DiGraph (n : Nat) where
  edge : Fin n → Fin n → Prop

/-- A directed walk from `s` to `v` of exact length `k`, built from the source. -/
inductive Walk {n : Nat} (G : DiGraph n) (s : Fin n) : Fin n → Nat → Prop where
  | nil : Walk G s s 0
  | snoc {u v : Fin n} {k : Nat} : Walk G s u k → G.edge u v → Walk G s v (k + 1)

/-- Reachability from `s` to `v` in `G`. -/
def Reachable {n : Nat} (G : DiGraph n) (s v : Fin n) : Prop :=
  ∃ k, Walk G s v k

/-- `d` is the unweighted shortest-path distance from `s` to `v` in `G`. -/
def IsDist {n : Nat} (G : DiGraph n) (s v : Fin n) (d : Nat) : Prop :=
  Walk G s v d ∧ ∀ k, Walk G s v k → d ≤ k

/-- Shortest-path distance is unique. -/
theorem isDist_unique {n : Nat} {G : DiGraph n} {s v : Fin n} {d₁ d₂ : Nat}
    (h₁ : IsDist G s v d₁) (h₂ : IsDist G s v d₂) : d₁ = d₂ :=
  Nat.le_antisymm (h₁.2 d₂ h₂.1) (h₂.2 d₁ h₁.1)

/-- The source has shortest-path distance 0 to itself. -/
theorem isDist_self {n : Nat} (G : DiGraph n) (s : Fin n) : IsDist G s s 0 :=
  ⟨Walk.nil, fun _ _ => Nat.zero_le _⟩

/-- Helper: well-ordering on `Nat` for predicates on walk lengths. -/
private theorem exists_min_nat (P : Nat → Prop) :
    ∀ k, P k → ∃ d, P d ∧ ∀ m, P m → d ≤ m := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ m, m < k ∧ P m
    · rcases h with ⟨m, hmk, hm⟩
      exact ih m hmk hm
    · refine ⟨k, hk, fun m hm => ?_⟩
      cases Nat.lt_or_ge m k with
      | inl hlt => exact False.elim (h ⟨m, hlt, hm⟩)
      | inr hge => exact hge

/-- Every reachable vertex has a shortest-path distance `d ≤ k` for any walk of length `k`. -/
theorem exists_isDist_le {n : Nat} {G : DiGraph n} {s v : Fin n} {k : Nat}
    (hw : Walk G s v k) : ∃ d, IsDist G s v d ∧ d ≤ k := by
  rcases exists_min_nat (Walk G s v) k hw with ⟨d, hd, hmin⟩
  exact ⟨d, ⟨hd, hmin⟩, hmin k hw⟩

/-- Triangle inequality for unweighted shortest-path distances. -/
theorem isDist_triangle {n : Nat} {G : DiGraph n} {s u v : Fin n} {du dv : Nat}
    (hu : IsDist G s u du) (hv : IsDist G s v dv) (he : G.edge u v) :
    dv ≤ du + 1 :=
  hv.2 (du + 1) (Walk.snoc hu.1 he)

/--
  A residual graph transition `G -> G'` is a shortest-path augmentation step from `s`
  if every newly introduced edge `(v, u) ∈ E' \ E` is the reverse of an edge `(u, v)`
  lying on a shortest path from `s` in `G` (i.e., `dist(G, s, v) = dist(G, s, u) + 1`).
-/
def IsShortestAugStep {n : Nat} (G G' : DiGraph n) (s : Fin n) : Prop :=
  ∀ v u, G'.edge v u → ¬ G.edge v u →
    G.edge u v ∧ ∃ du dv, IsDist G s u du ∧ IsDist G s v dv ∧ dv = du + 1

/-- Multi-step sequence of shortest-path augmentations (reflexive-transitive closure). -/
inductive IsShortestAugSeq {n : Nat} (s : Fin n) : DiGraph n → DiGraph n → Prop where
  | refl (G : DiGraph n) : IsShortestAugSeq s G G
  | step {G₁ G₂ G₃ : DiGraph n} :
      IsShortestAugSeq s G₁ G₂ → IsShortestAugStep G₂ G₃ s → IsShortestAugSeq s G₁ G₃

/--
  Core walk-level monotonicity lemma: every walk of length `k` from `s` to `v` in `G'`
  implies `v` is reachable in `G` with shortest-path distance `d ≤ k`.
-/
theorem walk_dist_mono {n : Nat} {G G' : DiGraph n} {s : Fin n}
    (hstep : IsShortestAugStep G G' s) :
    ∀ {v : Fin n} {k : Nat}, Walk G' s v k → ∃ d, IsDist G s v d ∧ d ≤ k := by
  intro v k hw
  induction hw with
  | nil =>
    exact ⟨0, isDist_self G s, Nat.le_refl 0⟩
  | @snoc u v k _ huv ih =>
    rcases ih with ⟨du, hdu, hduk⟩
    by_cases hG : G.edge u v
    · rcases exists_isDist_le (Walk.snoc hdu.1 hG) with ⟨dv, hdv, hdv_le⟩
      exact ⟨dv, hdv, Nat.le_trans hdv_le (Nat.succ_le_succ hduk)⟩
    · rcases hstep u v huv hG with ⟨_, dv', du', hdv', hdu', heq⟩
      have hdu_eq : du' = du := isDist_unique hdu' hdu
      have hdv_le : dv' ≤ k + 1 := by
        have h1 : dv' + 1 = du := hdu_eq ▸ heq.symm
        omega
      exact ⟨dv', hdv', hdv_le⟩

/--
  **Theorem 1 (Edmonds-Karp Distance Monotonicity — Single Step):**
  After a shortest-path augmentation step `G -> G'`, if `v` has shortest-path
  distance `d'` from `s` in `G'`, then `v` was already reachable in `G` with
  shortest-path distance `d ≤ d'`.
-/
theorem distance_monotonicity_exists {n : Nat} {G G' : DiGraph n} {s v : Fin n} {d' : Nat}
    (hstep : IsShortestAugStep G G' s) (hd' : IsDist G' s v d') :
    ∃ d, IsDist G s v d ∧ d ≤ d' :=
  walk_dist_mono hstep hd'.1

/--
  **Theorem 1b (Edmonds-Karp Distance Monotonicity — Explicit Distances):**
  If `dist(G, s, v) = d` and `dist(G', s, v) = d'` after a shortest-path
  augmentation step `G -> G'`, then `d ≤ d'`.
-/
theorem distance_monotonicity {n : Nat} {G G' : DiGraph n} {s v : Fin n} {d d' : Nat}
    (hstep : IsShortestAugStep G G' s)
    (hd : IsDist G s v d) (hd' : IsDist G' s v d') : d ≤ d' := by
  rcases distance_monotonicity_exists hstep hd' with ⟨d₀, hd₀, hle⟩
  rw [isDist_unique hd hd₀]
  exact hle

/--
  **Multi-Step Distance Monotonicity:**
  Across any finite sequence of shortest-path augmentations `G ->* G'`,
  shortest-path distances from `s` never decrease.
-/
theorem distance_monotonicity_seq_exists {n : Nat} {G G' : DiGraph n} {s v : Fin n} {d' : Nat}
    (hseq : IsShortestAugSeq s G G') (hd' : IsDist G' s v d') :
    ∃ d, IsDist G s v d ∧ d ≤ d' := by
  induction hseq generalizing d' with
  | refl =>
    exact ⟨d', hd', Nat.le_refl d'⟩
  | step _ hstep ih =>
    rcases distance_monotonicity_exists hstep hd' with ⟨d_mid, hd_mid, hle_mid⟩
    rcases ih hd_mid with ⟨d₀, hd₀, hle₀⟩
    exact ⟨d₀, hd₀, Nat.le_trans hle₀ hle_mid⟩

theorem distance_monotonicity_seq {n : Nat} {G G' : DiGraph n} {s v : Fin n} {d d' : Nat}
    (hseq : IsShortestAugSeq s G G')
    (hd : IsDist G s v d) (hd' : IsDist G' s v d') : d ≤ d' := by
  rcases distance_monotonicity_seq_exists hseq hd' with ⟨d₀, hd₀, hle⟩
  rw [isDist_unique hd hd₀]
  exact hle

/--
  **Theorem 2 (Critical Edge Distance Jump):**
  Suppose edge `(u, v)` lies on a shortest path from `s` in `G`
  (`dist(G, s, v) = dist(G, s, u) + 1`), and after a sequence of shortest-path
  augmentations reaching `G₁`, edge `(u, v)` is absent in `G₁` (`¬ G₁.edge u v`)
  and reappears in the next shortest-path augmentation step `G₁ -> G₂` (`G₂.edge u v`).
  Then:
  1. At `G₁` (when the reverse edge `(v, u)` is augmented), `dist(G₁, s, u) ≥ dist(G, s, u) + 2`.
  2. At `G₂` (when `(u, v)` has reappeared), if `u` is reachable in `G₂`,
     `dist(G₂, s, u) ≥ dist(G, s, u) + 2`.
-/
theorem critical_edge_distance_jump {n : Nat} {G G₁ G₂ : DiGraph n} {s u v : Fin n}
    {du dv : Nat}
    (hdu : IsDist G s u du)
    (hdv : IsDist G s v dv)
    (hsp : dv = du + 1)
    (hseq : IsShortestAugSeq s G G₁)
    (hstep : IsShortestAugStep G₁ G₂ s)
    (habsent : ¬ G₁.edge u v)
    (hreappear : G₂.edge u v) :
    (∃ du₁, IsDist G₁ s u du₁ ∧ du + 2 ≤ du₁) ∧
    (∀ du₂, IsDist G₂ s u du₂ → du + 2 ≤ du₂) := by
  let _ := hdu
  rcases hstep u v hreappear habsent with ⟨_, dv₁, du₁, hdv₁, hdu₁, hrev⟩
  have hdv_mono : dv ≤ dv₁ := distance_monotonicity_seq hseq hdv hdv₁
  have hjump₁ : du + 2 ≤ du₁ := by omega
  refine ⟨⟨du₁, hdu₁, hjump₁⟩, ?_⟩
  intro du₂ hdu₂
  have hdu_mono : du₁ ≤ du₂ := distance_monotonicity hstep hdu₁ hdu₂
  exact Nat.le_trans hjump₁ hdu_mono

/--
  **Corollarial Re-Criticality Bound:**
  If an edge `(u, v)` is critical on `G` and becomes critical again on `G'`
  after disappearing at `G₁` and reappearing at `G₂` (with `G ->* G₁ -> G₂ ->* G'`),
  then `dist(G', s, u) ≥ dist(G, s, u) + 2`.
-/
theorem critical_edge_jump_seq {n : Nat} {G G₁ G₂ G' : DiGraph n} {s u v : Fin n}
    {du dv du' : Nat}
    (hdu : IsDist G s u du)
    (hdv : IsDist G s v dv)
    (hsp : dv = du + 1)
    (hseq₁ : IsShortestAugSeq s G G₁)
    (hstep : IsShortestAugStep G₁ G₂ s)
    (hseq₂ : IsShortestAugSeq s G₂ G')
    (habsent : ¬ G₁.edge u v)
    (hreappear : G₂.edge u v)
    (hdu' : IsDist G' s u du') :
    du + 2 ≤ du' := by
  have hjump := (critical_edge_distance_jump hdu hdv hsp hseq₁ hstep habsent hreappear).2
  rcases distance_monotonicity_seq_exists hseq₂ hdu' with ⟨du₂, hdu₂, hle⟩
  exact Nat.le_trans (hjump du₂ hdu₂) hle

#print axioms Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity_exists
#print axioms Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity
#print axioms Algorithms.EdmondsKarpDistanceMonotonicity.distance_monotonicity_seq
#print axioms Algorithms.EdmondsKarpDistanceMonotonicity.critical_edge_distance_jump
#print axioms Algorithms.EdmondsKarpDistanceMonotonicity.critical_edge_jump_seq

end Algorithms.EdmondsKarpDistanceMonotonicity
