/-
  Greedy Interval Scheduling: Earliest Finish Time Optimality
  (Kleinberg–Tardos, Exchange / Stays-Ahead Argument)
  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.IntervalScheduling

/-- A half-open (or closed non-degenerate) interval `[start, finish)` with `start < finish`. -/
structure Interval where
  start : Nat
  finish : Nat
  valid : start < finish
deriving DecidableEq

/-- Two intervals are compatible (non-overlapping) if one finishes no later than the other starts. -/
def Compatible (a b : Interval) : Prop :=
  a.finish ≤ b.start ∨ b.finish ≤ a.start

/-- A schedule is valid if its intervals are pairwise compatible. -/
def PairwiseCompatible (xs : List Interval) : Prop :=
  xs.Pairwise Compatible

/-- A list of intervals is sorted in non-decreasing order of finish time. -/
inductive SortedByFinish : List Interval → Prop where
  | nil : SortedByFinish []
  | single (a : Interval) : SortedByFinish [a]
  | cons {a b : Interval} {xs : List Interval} :
      a.finish ≤ b.finish → SortedByFinish (b :: xs) → SortedByFinish (a :: b :: xs)

/-- A list of intervals forms a non-overlapping chain ordered from earliest to latest. -/
inductive IsChain : List Interval → Prop where
  | nil : IsChain []
  | single (a : Interval) : IsChain [a]
  | cons {a b : Interval} {xs : List Interval} :
      a.finish ≤ b.start → IsChain (b :: xs) → IsChain (a :: b :: xs)

/-- Insert an interval into a list sorted by finish time. -/
def insertByFinish (x : Interval) : List Interval → List Interval
  | [] => [x]
  | y :: ys => if x.finish ≤ y.finish then x :: y :: ys else y :: insertByFinish x ys

/-- Insertion sort by finish time. -/
def sortByFinish : List Interval → List Interval
  | [] => []
  | x :: xs => insertByFinish x (sortByFinish xs)

/-- Auxiliary pass of the Earliest-Finish-Time (EFT) greedy algorithm on a finish-sorted list. -/
def greedyAux : Option Nat → List Interval → List Interval
  | _, [] => []
  | none, a :: rest => a :: greedyAux (some a.finish) rest
  | some f, a :: rest =>
    if f ≤ a.start then
      a :: greedyAux (some a.finish) rest
    else
      greedyAux (some f) rest

/-- Earliest-Finish-Time (EFT) greedy interval scheduling algorithm. -/
def greedySchedule (xs : List Interval) : List Interval :=
  greedyAux none (sortByFinish xs)

/-! ### Properties of `SortedByFinish` and `sortByFinish` -/

theorem sortedByFinish_tail {a : Interval} {xs : List Interval}
    (h : SortedByFinish (a :: xs)) : SortedByFinish xs := by
  cases h with
  | single _ => exact SortedByFinish.nil
  | cons _ hs => exact hs

theorem sortedByFinish_head_le {a : Interval} {xs : List Interval}
    (h : SortedByFinish (a :: xs)) : ∀ x ∈ xs, a.finish ≤ x.finish := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy => exact Nat.le_trans hab (ih hby x hxy)

theorem sortedByFinish_cons_of_le {a : Interval} {xs : List Interval}
    (hle : ∀ x ∈ xs, a.finish ≤ x.finish) (hs : SortedByFinish xs) :
    SortedByFinish (a :: xs) := by
  cases xs with
  | nil => exact SortedByFinish.single a
  | cons b ys => exact SortedByFinish.cons (hle b (List.Mem.head ys)) hs

theorem insertByFinish_mem (x y : Interval) (xs : List Interval) :
    y ∈ insertByFinish x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertByFinish]
  | cons a as ih =>
    simp only [insertByFinish]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem insertByFinish_sorted (x : Interval) {xs : List Interval}
    (hs : SortedByFinish xs) : SortedByFinish (insertByFinish x xs) := by
  induction xs with
  | nil => exact SortedByFinish.single x
  | cons a as ih =>
    simp only [insertByFinish]
    split
    · exact SortedByFinish.cons ‹x.finish ≤ a.finish› hs
    · have hlt : a.finish ≤ x.finish := Nat.le_of_lt (Nat.gt_of_not_le ‹¬ x.finish ≤ a.finish›)
      have htail := ih (sortedByFinish_tail hs)
      apply sortedByFinish_cons_of_le _ htail
      intro y hy
      rw [insertByFinish_mem] at hy
      cases hy with
      | inl hyx => rw [hyx]; exact hlt
      | inr has => exact sortedByFinish_head_le hs y has

theorem sortByFinish_sorted (xs : List Interval) : SortedByFinish (sortByFinish xs) := by
  induction xs with
  | nil => exact SortedByFinish.nil
  | cons a as ih => exact insertByFinish_sorted a ih

theorem length_insertByFinish (x : Interval) (xs : List Interval) :
    (insertByFinish x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [insertByFinish]
    split <;> simp [ih]

theorem length_sortByFinish (xs : List Interval) :
    (sortByFinish xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sortByFinish, length_insertByFinish, ih]

theorem mem_sortByFinish {x : Interval} {xs : List Interval} :
    x ∈ sortByFinish xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortByFinish]
  | cons a as ih =>
    simp [sortByFinish, insertByFinish_mem, ih]

/-! ### Properties of `IsChain` and `PairwiseCompatible` -/

theorem isChain_tail {a : Interval} {xs : List Interval}
    (h : IsChain (a :: xs)) : IsChain xs := by
  cases h with
  | single _ => exact IsChain.nil
  | cons _ hs => exact hs

theorem isChain_head_le_start {a : Interval} {xs : List Interval}
    (h : IsChain (a :: xs)) : ∀ x ∈ xs, a.finish ≤ x.start := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy =>
        have hb : b.finish ≤ x.start := ih hby x hxy
        have hbv : b.start < b.finish := b.valid
        omega

theorem isChain_pairwiseCompatible {xs : List Interval} (h : IsChain xs) :
    PairwiseCompatible xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    apply List.Pairwise.cons
    · intro x hx
      exact Or.inl (isChain_head_le_start h x hx)
    · exact ih (isChain_tail h)

theorem compatible_symm {a b : Interval} (h : Compatible a b) : Compatible b a := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem compatible_finish_le_start {a b : Interval}
    (hc : Compatible a b) (hf : a.finish ≤ b.finish) : a.finish ≤ b.start := by
  cases hc with
  | inl h => exact h
  | inr h =>
    have ha := a.valid
    omega

theorem insertByFinish_isChain {x : Interval} {xs : List Interval}
    (hc : IsChain xs) (hcomp : ∀ y ∈ xs, Compatible x y) :
    IsChain (insertByFinish x xs) := by
  induction xs with
  | nil => exact IsChain.single x
  | cons a as ih =>
    simp only [insertByFinish]
    split
    · rename_i hle
      have hxa : x.finish ≤ a.start :=
        compatible_finish_le_start (hcomp a (List.Mem.head as)) hle
      exact IsChain.cons hxa hc
    · rename_i hnle
      have hax : a.finish ≤ x.start :=
        compatible_finish_le_start (compatible_symm (hcomp a (List.Mem.head as))) (by omega)
      have htail : IsChain (insertByFinish x as) :=
        ih (isChain_tail hc) (fun y hy => hcomp y (List.Mem.tail a hy))
      cases hres : insertByFinish x as with
      | nil =>
        have hlen := length_insertByFinish x as
        rw [hres] at hlen
        simp at hlen
      | cons b bs =>
        have hb_mem : b ∈ insertByFinish x as := by rw [hres]; exact List.Mem.head bs
        rw [insertByFinish_mem] at hb_mem
        have hab : a.finish ≤ b.start := by
          cases hb_mem with
          | inl hbx => rw [hbx]; exact hax
          | inr hbas => exact isChain_head_le_start hc b hbas
        rw [hres] at htail
        exact IsChain.cons hab htail

theorem sortByFinish_isChain {xs : List Interval} (h : PairwiseCompatible xs) :
    IsChain (sortByFinish xs) := by
  induction xs with
  | nil => exact IsChain.nil
  | cons a as ih =>
    cases h with
    | cons hhead htail =>
      apply insertByFinish_isChain (ih htail)
      intro y hy
      rw [mem_sortByFinish] at hy
      exact hhead y hy

/-! ### Validity of the Greedy Schedule -/

theorem greedyAux_subset (f : Option Nat) (L : List Interval) :
    ∀ x ∈ greedyAux f L, x ∈ L := by
  induction L generalizing f with
  | nil => intro x hx; cases f <;> simp [greedyAux] at hx
  | cons a rest ih =>
    cases f with
    | none =>
      intro x hx
      simp only [greedyAux, List.mem_cons] at hx
      cases hx with
      | inl hxa => rw [hxa]; exact List.Mem.head rest
      | inr hxr => exact List.Mem.tail a (ih (some a.finish) x hxr)
    | some t =>
      intro x hx
      simp only [greedyAux] at hx
      split at hx
      · simp only [List.mem_cons] at hx
        cases hx with
        | inl hxa => rw [hxa]; exact List.Mem.head rest
        | inr hxr => exact List.Mem.tail a (ih (some a.finish) x hxr)
      · exact List.Mem.tail a (ih (some t) x hx)

theorem greedySchedule_subset (xs : List Interval) :
    ∀ x ∈ greedySchedule xs, x ∈ xs := by
  intro x hx
  exact mem_sortByFinish.mp (greedyAux_subset none (sortByFinish xs) x hx)

theorem greedyAux_start_ge (t : Nat) (L : List Interval) :
    ∀ x ∈ greedyAux (some t) L, t ≤ x.start := by
  induction L generalizing t with
  | nil => intro x hx; simp [greedyAux] at hx
  | cons a rest ih =>
    intro x hx
    simp only [greedyAux] at hx
    split at hx
    · rename_i hta
      simp only [List.mem_cons] at hx
      cases hx with
      | inl hxa => rw [hxa]; exact hta
      | inr hxr =>
        have hax : a.finish ≤ x.start := ih a.finish x hxr
        have hav : a.start < a.finish := a.valid
        omega
    · exact ih t x hx

theorem greedyAux_isChain (f : Option Nat) (L : List Interval) :
    IsChain (greedyAux f L) := by
  induction L generalizing f with
  | nil => cases f <;> exact IsChain.nil
  | cons a rest ih =>
    cases f with
    | none =>
      simp only [greedyAux]
      have htail := ih (some a.finish)
      cases hres : greedyAux (some a.finish) rest with
      | nil => exact IsChain.single a
      | cons b bs =>
        have hb : a.finish ≤ b.start := by
          apply greedyAux_start_ge a.finish rest b
          rw [hres]; exact List.Mem.head bs
        rw [hres] at htail
        exact IsChain.cons hb htail
    | some t =>
      simp only [greedyAux]
      split
      · have htail := ih (some a.finish)
        cases hres : greedyAux (some a.finish) rest with
        | nil => exact IsChain.single a
        | cons b bs =>
          have hb : a.finish ≤ b.start := by
            apply greedyAux_start_ge a.finish rest b
            rw [hres]; exact List.Mem.head bs
          rw [hres] at htail
          exact IsChain.cons hb htail
      · exact ih (some t)

/-- The EFT greedy schedule is always valid (pairwise compatible). -/
theorem greedySchedule_valid (xs : List Interval) :
    PairwiseCompatible (greedySchedule xs) :=
  isChain_pairwiseCompatible (greedyAux_isChain none (sortByFinish xs))

/-! ### Stays-Ahead Lemma & Exchange Argument -/

/-- A schedule `S` respects threshold `f` if its first interval (when nonempty) starts at or after `f`. -/
def StartsAfter : Option Nat → List Interval → Prop
  | some t, a :: _ => t ≤ a.start
  | _, _ => True

/-- **Stays-Ahead Invariant**: For any finish-sorted list `L`, threshold `f`, and valid chain `S`
    drawn from `L` starting at or after `f`, the greedy schedule has length at least `S.length`
    AND for every index `i < S.length`, the `i`-th greedy interval finishes no later than the
    `i`-th interval of `S`. -/
theorem greedyAux_stays_ahead (L : List Interval) (hL : SortedByFinish L) :
    ∀ (f : Option Nat) (S : List Interval),
      IsChain S →
      (∀ a ∈ S, a ∈ L) →
      StartsAfter f S →
      ∃ hlen : S.length ≤ (greedyAux f L).length,
        ∀ (i : Nat) (hi : i < S.length),
          ((greedyAux f L)[i]'(Nat.lt_of_lt_of_le hi hlen)).finish ≤ (S[i]'hi).finish := by
  induction L with
  | nil =>
    intro f S _ hsub _
    cases S with
    | nil =>
      refine ⟨Nat.zero_le _, ?_⟩
      intro i hi; cases hi
    | cons a _ =>
      have := hsub a (List.Mem.head _)
      cases this
  | cons x rest ih =>
    intro f S hchain hsub hstart
    have hrest : SortedByFinish rest := sortedByFinish_tail hL
    have handle_pick :
        ∃ hlen : S.length ≤ (x :: greedyAux (some x.finish) rest).length,
          ∀ (i : Nat) (hi : i < S.length),
            ((x :: greedyAux (some x.finish) rest)[i]'(Nat.lt_of_lt_of_le hi hlen)).finish ≤
              (S[i]'hi).finish := by
      cases S with
      | nil =>
        refine ⟨Nat.zero_le _, ?_⟩
        intro i hi; cases hi
      | cons a as =>
        have ha_in : a ∈ x :: rest := hsub a (List.Mem.head as)
        have hxa_fin : x.finish ≤ a.finish := by
          cases ha_in with
          | head => exact Nat.le_refl _
          | tail _ h => exact sortedByFinish_head_le hL a h
        have has_sub : ∀ c ∈ as, c ∈ rest := by
          intro c hc
          have hc_in : c ∈ x :: rest := hsub c (List.Mem.tail a hc)
          cases hc_in with
          | head =>
            have hax : a.finish ≤ x.start := isChain_head_le_start hchain x hc
            have hxv : x.start < x.finish := x.valid
            omega
          | tail _ hcr => exact hcr
        have has_start : StartsAfter (some x.finish) as := by
          cases as with
          | nil => trivial
          | cons b bs =>
            have hab : a.finish ≤ b.start := isChain_head_le_start hchain b (List.Mem.head bs)
            exact Nat.le_trans hxa_fin hab
        obtain ⟨hlen_as, hstays_as⟩ :=
          ih hrest (some x.finish) as (isChain_tail hchain) has_sub has_start
        have hlen : (a :: as).length ≤ (x :: greedyAux (some x.finish) rest).length := by
          simp only [List.length_cons]
          omega
        refine ⟨hlen, ?_⟩
        intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact hxa_fin
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hstays_as i' (Nat.lt_of_succ_lt_succ hi)
    cases f with
    | none =>
      simpa [greedyAux] using handle_pick
    | some t =>
      simp only [greedyAux]
      split
      · exact handle_pick
      · rename_i hnt
        have hsub_rest : ∀ c ∈ S, c ∈ rest := by
          intro c hc
          have hc_in : c ∈ x :: rest := hsub c hc
          cases hc_in with
          | head =>
            cases S with
            | nil => cases hc
            | cons a as =>
              have hta : t ≤ a.start := hstart
              cases hc with
              | head => exact absurd hta hnt
              | tail _ hxas =>
                have hax : a.finish ≤ x.start := isChain_head_le_start hchain x hxas
                have hav : a.start < a.finish := a.valid
                omega
          | tail _ hcr => exact hcr
        exact ih hrest (some t) S hchain hsub_rest hstart

/-! ### Main Theorem: Optimality of Earliest-Finish-Time Greedy Scheduling -/

/-- **Earliest-Finish-Time Greedy Optimality Theorem (Kleinberg–Tardos)**:
    For any collection of intervals `xs`, the EFT greedy schedule `greedySchedule xs`:
    1. consists solely of intervals from `xs`,
    2. is valid (pairwise compatible),
    3. achieves maximum cardinality among all pairwise compatible schedules drawn from `xs`, and
    4. stays ahead of every valid chain `S'` (every `i`-th greedy interval finishes no later
       than the `i`-th interval of `S'`). -/
theorem greedySchedule_optimal (xs : List Interval) :
    (∀ a ∈ greedySchedule xs, a ∈ xs) ∧
    PairwiseCompatible (greedySchedule xs) ∧
    (∀ S : List Interval,
      (∀ a ∈ S, a ∈ xs) → PairwiseCompatible S → S.length ≤ (greedySchedule xs).length) ∧
    (∀ S : List Interval,
      (∀ a ∈ S, a ∈ xs) → IsChain S →
      ∃ hlen : S.length ≤ (greedySchedule xs).length,
        ∀ (i : Nat) (hi : i < S.length),
          ((greedySchedule xs)[i]'(Nat.lt_of_lt_of_le hi hlen)).finish ≤ (S[i]'hi).finish) := by
  refine ⟨greedySchedule_subset xs, greedySchedule_valid xs, ?_, ?_⟩
  · intro S hsub hcompat
    let S' := sortByFinish S
    have hchain : IsChain S' := sortByFinish_isChain hcompat
    have hsub' : ∀ a ∈ S', a ∈ sortByFinish xs := by
      intro a ha
      rw [mem_sortByFinish]
      exact hsub a (mem_sortByFinish.mp ha)
    obtain ⟨hlen, _⟩ :=
      greedyAux_stays_ahead (sortByFinish xs) (sortByFinish_sorted xs) none S' hchain hsub' trivial
    simpa [S', length_sortByFinish, greedySchedule] using hlen
  · intro S hsub hchain
    have hsub' : ∀ a ∈ S, a ∈ sortByFinish xs := by
      intro a ha
      exact mem_sortByFinish.mpr (hsub a ha)
    exact greedyAux_stays_ahead (sortByFinish xs) (sortByFinish_sorted xs) none S hchain hsub' trivial

end Algorithms.IntervalScheduling

#print axioms Algorithms.IntervalScheduling.greedySchedule_valid
#print axioms Algorithms.IntervalScheduling.greedyAux_stays_ahead
#print axioms Algorithms.IntervalScheduling.greedySchedule_optimal
