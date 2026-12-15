/-
  Theorem 74: Online Paging & Cache Replacement — Marking / LRU k-Competitiveness
  (Sleator & Tarjan, 1985)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero sorry.
-/

namespace Algorithms.PagingLRU

/-- Deduplicate a list of page IDs. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Number of distinct pages in a list. -/
def numDistinct (l : List Nat) : Nat := (dedup l).length

theorem mem_dedup {x : Nat} : ∀ (l : List Nat), x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    split
    · rename_i hy
      rw [mem_dedup ys]
      constructor
      · exact List.mem_cons_of_mem y
      · intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact hy
        · exact h'
    · simp [mem_dedup ys]

theorem dedup_nodup : ∀ (l : List Nat), (dedup l).Nodup
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    split
    · exact dedup_nodup ys
    · rename_i hny
      rw [List.nodup_cons]
      refine ⟨?_, dedup_nodup ys⟩
      rw [mem_dedup ys]
      exact hny

/-- Remove the first occurrence of `a` from a list. -/
def eraseFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem eraseFirst_length_lt {a : Nat} :
    ∀ (l : List Nat), a ∈ l → (eraseFirst a l).length + 1 = l.length
  | [], h => by contradiction
  | x :: xs, h => by
    simp only [eraseFirst]
    split
    · simp
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hne
      · have ih := eraseFirst_length_lt xs h'
        simp [ih]

theorem mem_eraseFirst_of_ne {a b : Nat} (hne : b ≠ a) :
    ∀ (l : List Nat), b ∈ l → b ∈ eraseFirst a l
  | [], h => by contradiction
  | x :: xs, h => by
    simp only [eraseFirst]
    split
    · rename_i hxa
      subst hxa
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hne
      · exact h'
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_eraseFirst_of_ne hne xs h')

/-- Pigeonhole / Nodup subset length bound: if `l₁` has no duplicates and every
    element of `l₁` belongs to `l₂`, then `l₁.length ≤ l₂.length`. -/
theorem nodup_length_le_of_subset :
    ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ eraseFirst x l₂ := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact mem_eraseFirst_of_ne hne l₂ (hsub y (List.mem_cons_of_mem x hy))
    have ih := nodup_length_le_of_subset xs (eraseFirst x l₂) hnd.2 hsub'
    have hlen := eraseFirst_length_lt l₂ hx
    simp only [List.length_cons]
    omega

theorem numDistinct_le_of_subset {l₁ l₂ : List Nat} (h : ∀ x ∈ l₁, x ∈ l₂) :
    numDistinct l₁ ≤ l₂.length := by
  unfold numDistinct
  apply nodup_length_le_of_subset (dedup l₁) l₂ (dedup_nodup l₁)
  intro x hx
  exact h x ((mem_dedup l₁).mp hx)

/-! ### Part 1: Phase Decomposition into Maximal `k`-Distinct-Page Blocks -/

/-- A list of contiguous phases is a valid `k`-phase decomposition of `reqs` if:
    - flattening the phases recovers `reqs`;
    - every phase is non-empty and has at most `k` distinct pages;
    - for every adjacent pair `(P, Q)`, `P ++ [Q.head]` has at least `k + 1` distinct pages. -/
def ValidPhases (k : Nat) : List (List Nat) → Prop
  | [] => True
  | [P] => P ≠ [] ∧ numDistinct P ≤ k
  | P :: Q :: rest =>
    P ≠ [] ∧ numDistinct P ≤ k ∧
    (∃ q qt, Q = q :: qt ∧ k + 1 ≤ numDistinct (P ++ [q])) ∧
    ValidPhases k (Q :: rest)

/-- Auxiliary greedy phase builder: `cur` is the current phase (in reverse order),
    `seen` is the duplicate-free list of distinct pages in `cur`. -/
def buildPhasesAux (k : Nat) (cur : List Nat) (seen : List Nat) :
    List Nat → List (List Nat)
  | [] => [cur.reverse]
  | p :: rest =>
    if p ∈ seen then
      buildPhasesAux k (p :: cur) seen rest
    else if seen.length < k then
      buildPhasesAux k (p :: cur) (p :: seen) rest
    else
      cur.reverse :: buildPhasesAux k [p] [p] rest

/-- Greedy phase decomposition of a request sequence `reqs` for cache size `k ≥ 1`. -/
def decomposePhases (k : Nat) : List Nat → List (List Nat)
  | [] => []
  | p :: rest => buildPhasesAux k [p] [p] rest

theorem buildPhasesAux_flatten (k : Nat) :
    ∀ (cur seen reqs : List Nat),
      (buildPhasesAux k cur seen reqs).flatten = cur.reverse ++ reqs
  | cur, seen, [] => by simp [buildPhasesAux]
  | cur, seen, p :: rest => by
    simp only [buildPhasesAux]
    split
    · rw [buildPhasesAux_flatten k (p :: cur) seen rest]
      simp [List.reverse_cons, List.append_assoc]
    · split
      · rw [buildPhasesAux_flatten k (p :: cur) (p :: seen) rest]
        simp [List.reverse_cons, List.append_assoc]
      · simp only [List.flatten_cons]
        rw [buildPhasesAux_flatten k [p] [p] rest]
        simp

theorem decomposePhases_flatten (k : Nat) (reqs : List Nat) :
    (decomposePhases k reqs).flatten = reqs := by
  cases reqs with
  | nil => rfl
  | cons p rest =>
    simp [decomposePhases, buildPhasesAux_flatten]

theorem numDistinct_eq_of_nodup_equiv {l seen : List Nat}
    (hnd : seen.Nodup) (hiff : ∀ x, x ∈ l ↔ x ∈ seen) :
    numDistinct l = seen.length := by
  have h1 : numDistinct l ≤ seen.length :=
    numDistinct_le_of_subset (fun x hx => (hiff x).mp hx)
  have h2 : seen.length ≤ numDistinct l := by
    unfold numDistinct
    apply nodup_length_le_of_subset seen (dedup l) hnd
    intro x hx
    exact (mem_dedup l).mpr ((hiff x).mpr hx)
  omega

theorem buildPhasesAux_valid (k : Nat) (hk : 1 ≤ k) :
    ∀ (reqs cur seen : List Nat),
      cur ≠ [] →
      seen.Nodup →
      seen.length ≤ k →
      (∀ x, x ∈ cur ↔ x ∈ seen) →
      ValidPhases k (buildPhasesAux k cur seen reqs) ∧
      ∃ hd tl, buildPhasesAux k cur seen reqs = hd :: tl ∧
        ∀ q, cur.reverse = q :: cur.reverse.tail → hd.head? = some q
  | [], cur, seen, hcur, hnd, hlen, hiff => by
    have hrev_ne : cur.reverse ≠ [] := by
      intro h; exact hcur (List.reverse_eq_nil_iff.mp h)
    have hdist : numDistinct cur.reverse = seen.length :=
      numDistinct_eq_of_nodup_equiv hnd (fun x => by rw [List.mem_reverse]; exact hiff x)
    refine ⟨?_, cur.reverse, [], rfl, ?_⟩
    · simp only [buildPhasesAux, ValidPhases]
      exact ⟨hrev_ne, by omega⟩
    · intro q hq
      rw [hq]; rfl
  | p :: rest, cur, seen, hcur, hnd, hlen, hiff => by
    simp only [buildPhasesAux]
    split
    · rename_i hp
      have hiff' : ∀ x, x ∈ (p :: cur) ↔ x ∈ seen := by
        intro x; simp only [List.mem_cons, hiff x]
        constructor
        · rintro (rfl | hx); exact hp; exact hx
        · exact Or.inr
      have ih := buildPhasesAux_valid k hk rest (p :: cur) seen (by simp) hnd hlen hiff'
      refine ⟨ih.1, ?_⟩
      rcases ih.2 with ⟨hd, tl, heq, hhead⟩
      refine ⟨hd, tl, heq, ?_⟩
      intro q hq
      apply hhead q
      rw [List.reverse_cons, hq]
      simp
    · rename_i hnp
      split
      · rename_i hlt
        have hnd' : (p :: seen).Nodup := List.nodup_cons.mpr ⟨hnp, hnd⟩
        have hiff' : ∀ x, x ∈ (p :: cur) ↔ x ∈ (p :: seen) := by
          intro x; simp only [List.mem_cons, hiff x]
        have ih := buildPhasesAux_valid k hk rest (p :: cur) (p :: seen) (by simp) hnd' (by simp; omega) hiff'
        refine ⟨ih.1, ?_⟩
        rcases ih.2 with ⟨hd, tl, heq, hhead⟩
        refine ⟨hd, tl, heq, ?_⟩
        intro q hq
        apply hhead q
        rw [List.reverse_cons, hq]
        simp
      · rename_i hnlt
        have hseen_k : seen.length = k := by omega
        have hrev_ne : cur.reverse ≠ [] := by
          intro h; exact hcur (List.reverse_eq_nil_iff.mp h)
        have hdist : numDistinct cur.reverse = k := by
          rw [numDistinct_eq_of_nodup_equiv hnd (fun x => by rw [List.mem_reverse]; exact hiff x)]
          exact hseen_k
        have hdist_plus : numDistinct (cur.reverse ++ [p]) = k + 1 := by
          have hnd' : (p :: seen).Nodup := List.nodup_cons.mpr ⟨hnp, hnd⟩
          rw [numDistinct_eq_of_nodup_equiv hnd']
          · simp [hseen_k]
          · intro x
            simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, hiff x]
            exact Or.comm
        have ih := buildPhasesAux_valid k hk rest [p] [p] (by simp) (by simp) (by simp; omega) (by simp)
        rcases ih.2 with ⟨hd, tl, heq, hhead⟩
        have hhd_head : hd.head? = some p := hhead p rfl
        cases hhd : hd with
        | nil => rw [hhd] at hhd_head; contradiction
        | cons q qt =>
          rw [hhd] at hhd_head
          injection hhd_head with hqp
          subst hqp
          rw [heq, hhd] at ih ⊢
          refine ⟨?_, cur.reverse, (q :: qt) :: tl, rfl, ?_⟩
          · simp only [ValidPhases]
            exact ⟨hrev_ne, by omega, ⟨q, qt, rfl, by omega⟩, ih.1⟩
          · intro r hr
            rw [hr]; rfl

theorem decomposePhases_valid (k : Nat) (hk : 1 ≤ k) (reqs : List Nat) :
    ValidPhases k (decomposePhases k reqs) := by
  cases reqs with
  | nil => trivial
  | cons p rest =>
    exact (buildPhasesAux_valid k hk rest [p] [p] (by simp) (by simp) (by simp; omega) (by simp)).1

/-! ### Part 2: Marking Algorithms & Phase Upper Bound -/

/-- State of any marking paging algorithm:
    `cache` holds at most `k` pages, `marked` holds the pages requested in the
    current phase (always a duplicate-free subset of `cache`). -/
structure MarkingState where
  cache : List Nat
  marked : List Nat

/-- Evict one unmarked page from `cache` (if `cache.length ≥ k`), given an
    arbitrary eviction policy `chooseVictim : List Nat → List Nat → Nat`.
    Any marking algorithm (including LRU) never evicts a marked page. -/
def stepMarking (k : Nat) (evict : List Nat → List Nat → List Nat)
    (st : MarkingState) (p : Nat) : MarkingState × Bool :=
  if p ∈ st.marked then
    -- Already marked in current phase: guaranteed cache hit (0 faults)
    (st, false)
  else
    -- Start new phase if `marked` already has `k` pages; otherwise keep `marked`
    let marked' := if st.marked.length < k then st.marked else []
    if p ∈ st.cache then
      ({ cache := st.cache, marked := p :: marked' }, false)
    else
      let cacheAfterEvict :=
        if st.cache.length < k then st.cache else evict st.cache marked'
      ({ cache := p :: cacheAfterEvict, marked := p :: marked' }, true)

/-- Run a marking algorithm over a sequence of requests, returning final state and fault count. -/
def runMarking (k : Nat) (evict : List Nat → List Nat → List Nat)
    (st : MarkingState) : List Nat → MarkingState × Nat
  | [] => (st, 0)
  | p :: rest =>
    let (st1, fault) := stepMarking k evict st p
    let (st2, frest) := runMarking k evict st1 rest
    (st2, (if fault then 1 else 0) + frest)

/-- Total faults incurred by a marking algorithm on `reqs` from initial state `st`. -/
def markingFaults (k : Nat) (evict : List Nat → List Nat → List Nat)
    (st : MarkingState) (reqs : List Nat) : Nat :=
  (runMarking k evict st reqs).2

/-- A valid marking eviction policy preserves all currently marked pages and
    reduces cache size below `k`. -/
def ValidMarkingEvict (k : Nat) (evict : List Nat → List Nat → List Nat) : Prop :=
  ∀ (cache marked : List Nat),
    marked.Nodup → marked.length < k →
    (∀ x ∈ marked, x ∈ cache) →
    (evict cache marked).length < k ∧ (∀ x ∈ marked, x ∈ evict cache marked)

/-- Invariant maintained by every marking algorithm. -/
def MarkingInv (k : Nat) (st : MarkingState) : Prop :=
  st.marked.Nodup ∧ st.marked.length ≤ k ∧ st.cache.length ≤ k ∧
  ∀ x ∈ st.marked, x ∈ st.cache

theorem stepMarking_preserves_inv (k : Nat) (hk : 1 ≤ k)
    (evict : List Nat → List Nat → List Nat) (hevict : ValidMarkingEvict k evict)
    (st : MarkingState) (hinv : MarkingInv k st) (p : Nat) :
    MarkingInv k (stepMarking k evict st p).1 := by
  rcases hinv with ⟨hnd, hmlen, hclen, hsub⟩
  simp only [stepMarking]
  split
  · exact ⟨hnd, hmlen, hclen, hsub⟩
  · rename_i hnp
    split
    · rename_i hpc
      split
      · rename_i hlt
        refine ⟨List.nodup_cons.mpr ⟨hnp, hnd⟩, by simp; omega, hclen, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpc
        · exact hsub x hx'
      · refine ⟨by simp, by simp; omega, hclen, ?_⟩
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx; exact hpc
    · rename_i hnpc
      split
      · rename_i hlt
        have hmarked_lt : (if st.marked.length < k then st.marked else []).length < k := by
          split
          · assumption
          · simp; omega
        have hmarked_nd : (if st.marked.length < k then st.marked else []).Nodup := by
          split; exact hnd; simp
        have hmarked_sub : ∀ x ∈ (if st.marked.length < k then st.marked else []), x ∈ st.cache := by
          split; exact hsub; intro x hx; contradiction
        have hnp' : p ∉ (if st.marked.length < k then st.marked else []) := by
          split; exact hnp; simp
        refine ⟨List.nodup_cons.mpr ⟨hnp', hmarked_nd⟩, by simp; omega, by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p (hmarked_sub x hx')
      · rename_i hnlt
        have hmarked_lt : (if st.marked.length < k then st.marked else []).length < k := by
          split
          · assumption
          · simp; omega
        have hmarked_nd : (if st.marked.length < k then st.marked else []).Nodup := by
          split; exact hnd; simp
        have hmarked_sub : ∀ x ∈ (if st.marked.length < k then st.marked else []), x ∈ st.cache := by
          split; exact hsub; intro x hx; contradiction
        have hnp' : p ∉ (if st.marked.length < k then st.marked else []) := by
          split; exact hnp; simp
        have ⟨hev_len, hev_sub⟩ :=
          hevict st.cache (if st.marked.length < k then st.marked else []) hmarked_nd hmarked_lt hmarked_sub
        refine ⟨List.nodup_cons.mpr ⟨hnp', hmarked_nd⟩, by simp; omega, by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p (hev_sub x hx')

/-- Marking algorithm tracks exact `seen` set within a phase:
    if `st.marked` equals `seen` (up to membership, with `seen.Nodup` and `seen.length ≤ k`),
    then `runMarking` incurs at most `(k - seen.length) + k * (phases.length - 1)` faults. -/
theorem marking_buildPhases_bound (k : Nat) (hk : 1 ≤ k)
    (evict : List Nat → List Nat → List Nat) (hevict : ValidMarkingEvict k evict) :
    ∀ (reqs cur seen : List Nat) (st : MarkingState),
      MarkingInv k st →
      seen.Nodup →
      seen.length ≤ k →
      (∀ x, x ∈ st.marked ↔ x ∈ seen) →
      markingFaults k evict st reqs + seen.length ≤ k * (buildPhasesAux k cur seen reqs).length
  | [], cur, seen, st, _, _, hlen, _ => by
    simp [markingFaults, runMarking, buildPhasesAux]
    exact hlen
  | p :: rest, cur, seen, st, hinv, hnd, hlen, hiff => by
    have hmlen_eq : st.marked.length = seen.length := by
      have h1 : st.marked.length ≤ seen.length :=
        nodup_length_le_of_subset st.marked seen hinv.1 (fun x hx => (hiff x).mp hx)
      have h2 : seen.length ≤ st.marked.length :=
        nodup_length_le_of_subset seen st.marked hnd (fun x hx => (hiff x).mpr hx)
      omega
    have hinv1 : MarkingInv k (stepMarking k evict st p).1 :=
      stepMarking_preserves_inv k hk evict hevict st hinv p
    simp only [markingFaults, runMarking, buildPhasesAux]
    by_cases hp_seen : p ∈ seen
    · have hp_m : p ∈ st.marked := (hiff p).mpr hp_seen
      have hstep : stepMarking k evict st p = (st, false) := by
        simp [stepMarking, hp_m]
      rw [hstep]
      simp only [hp_seen, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
      have ih := marking_buildPhases_bound k hk evict hevict rest (p :: cur) seen st hinv hnd hlen hiff
      simp only [markingFaults] at ih
      exact ih
    · have hnp_m : p ∉ st.marked := fun h => hp_seen ((hiff p).mp h)
      simp only [hp_seen, ite_false]
      by_cases hlt : seen.length < k
      · have hmlt : st.marked.length < k := by omega
        have hstep_m : (stepMarking k evict st p).1.marked = p :: st.marked := by
          simp only [stepMarking, hnp_m, ite_false, hmlt, ite_true]
          split <;> rfl
        have hiff' : ∀ x, x ∈ (stepMarking k evict st p).1.marked ↔ x ∈ (p :: seen) := by
          intro x; rw [hstep_m]; simp only [List.mem_cons, hiff x]
        have hnd' : (p :: seen).Nodup := List.nodup_cons.mpr ⟨hp_seen, hnd⟩
        have ih := marking_buildPhases_bound k hk evict hevict rest (p :: cur) (p :: seen)
          (stepMarking k evict st p).1 hinv1 hnd' (by simp; omega) hiff'
        simp only [markingFaults, List.length_cons] at ih
        simp only [hlt, ite_true]
        have hbit : (if (stepMarking k evict st p).2 then 1 else 0) ≤ 1 := by
          cases (stepMarking k evict st p).2 <;> simp
        omega
      · have hmnlt : ¬ (st.marked.length < k) := by omega
        have hstep_m : (stepMarking k evict st p).1.marked = [p] := by
          simp only [stepMarking, hnp_m, ite_false, hmnlt, ite_false]
          split <;> rfl
        have hiff' : ∀ x, x ∈ (stepMarking k evict st p).1.marked ↔ x ∈ [p] := by
          intro x; rw [hstep_m]
        have ih := marking_buildPhases_bound k hk evict hevict rest [p] [p]
          (stepMarking k evict st p).1 hinv1 (by simp) (by simp; omega) hiff'
        simp only [markingFaults, List.length_singleton] at ih
        simp only [hlt, ite_false, List.length_cons]
        have hbit : (if (stepMarking k evict st p).2 then 1 else 0) ≤ 1 := by
          cases (stepMarking k evict st p).2 <;> simp
        have hmul : k * ((buildPhasesAux k [p] [p] rest).length + 1) =
            k * (buildPhasesAux k [p] [p] rest).length + k := Nat.mul_succ k _
        omega

/-- (1) Marking Phase Upper Bound: starting from any valid state with `st.marked = []`,
    every marking algorithm incurs at most `k * (decomposePhases k reqs).length` faults. -/
theorem marking_phase_upper_bound (k : Nat) (hk : 1 ≤ k)
    (evict : List Nat → List Nat → List Nat) (hevict : ValidMarkingEvict k evict)
    (st : MarkingState) (hinv : MarkingInv k st) (hempty : st.marked = [])
    (reqs : List Nat) :
    markingFaults k evict st reqs ≤ k * (decomposePhases k reqs).length := by
  cases reqs with
  | nil => simp [markingFaults, runMarking, decomposePhases]
  | cons p rest =>
    have hinv1 := stepMarking_preserves_inv k hk evict hevict st hinv p
    have hstep_m : (stepMarking k evict st p).1.marked = [p] := by
      simp only [stepMarking, hempty, List.not_mem_nil, ite_false, List.length_nil]
      split
      · simp
      · split <;> simp
    have hiff : ∀ x, x ∈ (stepMarking k evict st p).1.marked ↔ x ∈ [p] := by
      intro x; rw [hstep_m]
    have ih := marking_buildPhases_bound k hk evict hevict rest [p] [p]
      (stepMarking k evict st p).1 hinv1 (by simp) (by simp; omega) hiff
    simp only [markingFaults, runMarking, decomposePhases, List.length_singleton] at ih ⊢
    have hbit : (if (stepMarking k evict st p).2 then 1 else 0) ≤ 1 := by
      cases (stepMarking k evict st p).2 <;> simp
    omega

/-! ### Part 3: Offline Paging Lower Bound & Sleator–Tarjan k-Competitiveness -/

/-- Execution trace of ANY offline paging algorithm with cache capacity `k`.
    On a hit (`0` faults), the cache is unchanged and already contains `p`.
    On a fault (`+1` fault), the algorithm may transition to any cache of size `≤ k`
    containing `p`. -/
inductive OfflineRun (k : Nat) : List Nat → List Nat → List Nat → Nat → Prop where
  | nil {C : List Nat} :
      C.length ≤ k → OfflineRun k C [] C 0
  | hit {C C_out : List Nat} {p : Nat} {rest : List Nat} {f : Nat} :
      p ∈ C → C.length ≤ k →
      OfflineRun k C rest C_out f →
      OfflineRun k C (p :: rest) C_out f
  | fault {C C' C_out : List Nat} {p : Nat} {rest : List Nat} {f : Nat} :
      C.length ≤ k → C'.length ≤ k → p ∈ C' →
      OfflineRun k C' rest C_out f →
      OfflineRun k C (p :: rest) C_out (f + 1)

theorem offlineRun_split {k : Nat} :
    ∀ {s₁ s₂ C_in C_out : List Nat} {f : Nat},
      OfflineRun k C_in (s₁ ++ s₂) C_out f →
      ∃ C_mid f₁ f₂,
        OfflineRun k C_in s₁ C_mid f₁ ∧
        OfflineRun k C_mid s₂ C_out f₂ ∧
        f = f₁ + f₂
  | [], _, C_in, C_out, f, h => by
    have hlen : C_in.length ≤ k := by
      cases h with
      | nil hl => exact hl
      | hit _ hl _ => exact hl
      | fault hl _ _ _ => exact hl
    exact ⟨C_in, 0, f, OfflineRun.nil hlen, h, by omega⟩
  | p :: s₁, s₂, C_in, C_out, f, h => by
    cases h with
    | hit hp hl hrest =>
      have ⟨C_mid, f₁, f₂, h1, h2, hf⟩ := offlineRun_split hrest
      exact ⟨C_mid, f₁, f₂, OfflineRun.hit hp hl h1, h2, hf⟩
    | fault hl hl' hp' hrest =>
      have ⟨C_mid, f₁, f₂, h1, h2, hf⟩ := offlineRun_split hrest
      exact ⟨C_mid, f₁ + 1, f₂, OfflineRun.fault hl hl' hp' h1, h2, by omega⟩

theorem offlineRun_zero_faults {k : Nat} :
    ∀ {seq C_in C_out : List Nat},
      OfflineRun k C_in seq C_out 0 →
      C_out = C_in ∧ ∀ p ∈ seq, p ∈ C_in
  | [], _, _, h => by
    cases h with
    | nil _ => exact ⟨rfl, fun _ hx => by contradiction⟩
  | p :: rest, _, _, h => by
    cases h with
    | hit hp _ hrest =>
      have ⟨heq, hmem⟩ := offlineRun_zero_faults hrest
      refine ⟨heq, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact hmem x hx'

theorem offlineRun_last_mem {k : Nat} :
    ∀ {seq : List Nat} {q : Nat} {C_in C_out : List Nat} {f : Nat},
      OfflineRun k C_in (seq ++ [q]) C_out f →
      q ∈ C_out ∧ C_out.length ≤ k
  | [], q, _, _, _, h => by
    cases h with
    | hit hq hl hrest =>
      cases hrest with
      | nil _ => exact ⟨hq, hl⟩
    | fault _ hl' hq' hrest =>
      cases hrest with
      | nil _ => exact ⟨hq', hl'⟩
  | _ :: rest, q, _, _, _, h => by
    cases h with
    | hit _ _ hrest => exact offlineRun_last_mem hrest
    | fault _ _ _ hrest => exact offlineRun_last_mem hrest

/-- (2) Offline Phase Lower Bound: if `OPT` holds `q` in a cache of size `≤ k`
    and serves a sequence `seq` such that `q :: seq` contains at least `k + 1`
    distinct pages, then `OPT` must incur at least `1` page fault on `seq`. -/
theorem offline_phase_lower_bound {k : Nat} {C_in C_out seq : List Nat} {q f : Nat}
    (hrun : OfflineRun k C_in seq C_out f)
    (hlen : C_in.length ≤ k) (hq : q ∈ C_in)
    (hdist : k + 1 ≤ numDistinct (q :: seq)) :
    1 ≤ f := by
  by_cases hf : f = 0
  · subst hf
    have ⟨_, hmem⟩ := offlineRun_zero_faults hrun
    have hsub : ∀ x ∈ (q :: seq), x ∈ C_in := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hq
      · exact hmem x hx'
    have hle : numDistinct (q :: seq) ≤ C_in.length :=
      numDistinct_le_of_subset hsub
    omega
  · omega

/-- Shifted-phase induction for offline paging: given a current phase head `q ∈ C_in`
    and tail `t`, followed by `rest` phases forming a valid `k`-phase decomposition,
    `OPT` incurs at least `rest.length` faults. -/
theorem offline_shifted_phases_bound {k : Nat} :
    ∀ (rest : List (List Nat)) (q : Nat) (t C_in C_out : List Nat) (f : Nat),
      ValidPhases k ((q :: t) :: rest) →
      C_in.length ≤ k →
      q ∈ C_in →
      OfflineRun k C_in (t ++ rest.flatten) C_out f →
      rest.length ≤ f
  | [], _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | Q :: rest', q, t, C_in, C_out, f, hvalid, hlen, hq, hrun => by
    simp only [ValidPhases] at hvalid
    rcases hvalid with ⟨_, _, ⟨q₂, t₂, rfl, hdist⟩, hvalid_rest⟩
    have happ : t ++ ((q₂ :: t₂) :: rest').flatten = (t ++ [q₂]) ++ (t₂ ++ rest'.flatten) := by
      simp [List.flatten_cons, List.append_assoc]
    rw [happ] at hrun
    have ⟨C_mid, f₁, f₂, hrun1, hrun2, hf⟩ := offlineRun_split hrun
    have hdist' : k + 1 ≤ numDistinct (q :: (t ++ [q₂])) := by
      simpa [List.cons_append] using hdist
    have hf1 : 1 ≤ f₁ := offline_phase_lower_bound hrun1 hlen hq hdist'
    have ⟨hq₂, hlen₂⟩ := offlineRun_last_mem hrun1
    have hf2 : rest'.length ≤ f₂ :=
      offline_shifted_phases_bound rest' q₂ t₂ C_mid C_out f₂ hvalid_rest hlen₂ hq₂ hrun2
    simp only [List.length_cons]
    omega

/-- Multi-phase offline lower bound: across any valid `k`-phase decomposition `phases`,
    any offline algorithm incurs at least `phases.length - 1` faults. -/
theorem offline_phases_lower_bound {k : Nat} (phases : List (List Nat))
    (hvalid : ValidPhases k phases)
    {C_in C_out : List Nat} {optFaults : Nat}
    (hrun : OfflineRun k C_in phases.flatten C_out optFaults) :
    phases.length - 1 ≤ optFaults := by
  cases phases with
  | nil => simp
  | cons P rest =>
    have hPne : P ≠ [] := by
      cases rest with
      | nil => exact hvalid.1
      | cons _ _ => exact hvalid.1
    cases P with
    | nil => exact absurd rfl hPne
    | cons q t =>
      simp only [List.flatten_cons, List.cons_append] at hrun
      cases hrun with
      | hit hq hl hrest =>
        have hbound := offline_shifted_phases_bound rest q t C_in C_out optFaults hvalid hl hq hrest
        simp; exact hbound
      | fault _ hl' hq' hrest =>
        have hbound := offline_shifted_phases_bound rest q t _ C_out _ hvalid hl' hq' hrest
        simp; omega

/-- (3) Sleator–Tarjan k-Competitiveness Theorem (1985):
    For any cache size `k ≥ 1`, any marking algorithm (including LRU) starting from
    an unmarked valid state, any request sequence `reqs`, and ANY offline paging
    execution `OPT` on `reqs`,
    `markingFaults ≤ k * optFaults + k`. -/
theorem sleator_tarjan_k_competitive (k : Nat) (hk : 1 ≤ k)
    (evict : List Nat → List Nat → List Nat) (hevict : ValidMarkingEvict k evict)
    (st : MarkingState) (hinv : MarkingInv k st) (hempty : st.marked = [])
    (reqs : List Nat)
    {C_in C_out : List Nat} {optFaults : Nat}
    (hopt : OfflineRun k C_in reqs C_out optFaults) :
    markingFaults k evict st reqs ≤ k * optFaults + k := by
  let phases := decomposePhases k reqs
  have hvalid : ValidPhases k phases := decomposePhases_valid k hk reqs
  have hflat : phases.flatten = reqs := decomposePhases_flatten k reqs
  have hupper : markingFaults k evict st reqs ≤ k * phases.length :=
    marking_phase_upper_bound k hk evict hevict st hinv hempty reqs
  have hopt' : OfflineRun k C_in phases.flatten C_out optFaults := by
    rw [hflat]; exact hopt
  have hlower : phases.length - 1 ≤ optFaults :=
    offline_phases_lower_bound phases hvalid hopt'
  cases hlen : phases.length with
  | zero =>
    rw [hlen] at hupper
    omega
  | succ m =>
    rw [hlen] at hupper hlower
    have hmul : k * (m + 1) = k * m + k := Nat.mul_succ k m
    have hle : k * m ≤ k * optFaults := Nat.mul_le_mul_left k (by omega)
    omega

end Algorithms.PagingLRU

#print axioms Algorithms.PagingLRU.decomposePhases_valid
#print axioms Algorithms.PagingLRU.marking_phase_upper_bound
#print axioms Algorithms.PagingLRU.offline_phase_lower_bound
#print axioms Algorithms.PagingLRU.offline_phases_lower_bound
#print axioms Algorithms.PagingLRU.sleator_tarjan_k_competitive
