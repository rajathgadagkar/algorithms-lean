namespace Algorithms.BoyerMooreMajorityVote

/-- Number of occurrences of `x` in `xs`. -/
def count [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + count x ys

theorem count_append [DecidableEq α] (x : α) :
    ∀ (xs ys : List α), count x (xs ++ ys) = count x xs + count x ys
  | [], ys => by simp [count]
  | y :: ys, zs => by
    simp only [List.cons_append, count]
    rw [count_append x ys zs]
    omega

theorem count_singleton [DecidableEq α] (x a : α) :
    count x [a] = if a = x then 1 else 0 := by
  simp [count]

/-- Single step of the Boyer–Moore majority vote pass. -/
def boyerMooreStep [DecidableEq α] (state : Option α × Nat) (a : α) : Option α × Nat :=
  let (cand, c) := state
  if c = 0 then
    (some a, 1)
  else if cand = some a then
    (some a, c + 1)
  else
    (cand, c - 1)

/-- First pass of Boyer–Moore starting from a given `(candidate, count)` state. -/
def boyerMoorePassAux [DecidableEq α] (state : Option α × Nat) : List α → Option α × Nat
  | [] => state
  | x :: xs => boyerMoorePassAux (boyerMooreStep state x) xs

/-- First pass of Boyer–Moore majority vote over `xs`. -/
def boyerMoorePass [DecidableEq α] (xs : List α) : Option α × Nat :=
  boyerMoorePassAux (none, 0) xs

/-- Candidate returned by the first pass (returns `none` if the final counter is `0`). -/
def boyerMooreCandidate [DecidableEq α] (xs : List α) : Option α :=
  let (cand, c) := boyerMoorePass xs
  if c = 0 then none else cand

/-- Two-pass Boyer–Moore majority vote algorithm: returns `some m` iff `m` is a strict majority. -/
def boyerMooreMajority [DecidableEq α] (xs : List α) : Option α :=
  match boyerMooreCandidate xs with
  | none => none
  | some m => if 2 * count m xs > xs.length then some m else none

/--
Strong pairing/cancellation invariant for the Boyer–Moore pass on prefix `pref`:
1. `c ≤ pref.length`
2. If `cand = some x`, then `2 * count x pref ≤ pref.length + c`.
3. If `cand ≠ some x`, then `2 * count x pref + c ≤ pref.length`.
-/
def BoyerMooreInv [DecidableEq α] (pref : List α) (state : Option α × Nat) : Prop :=
  let (cand, c) := state
  c ≤ pref.length ∧
  (∀ x : α, cand = some x → 2 * count x pref ≤ pref.length + c) ∧
  (∀ x : α, cand ≠ some x → 2 * count x pref + c ≤ pref.length)

theorem boyerMooreInv_nil [DecidableEq α] : BoyerMooreInv ([] : List α) (none, 0) := by
  refine ⟨Nat.le_refl 0, ?_, ?_⟩
  · intro x h
    cases h
  · intro x _
    simp [count]

theorem boyerMooreInv_step [DecidableEq α] {pref : List α} {state : Option α × Nat} (a : α)
    (hinv : BoyerMooreInv pref state) :
    BoyerMooreInv (pref ++ [a]) (boyerMooreStep state a) := by
  rcases state with ⟨cand, c⟩
  rcases hinv with ⟨hcLen, hEq, hNe⟩
  unfold boyerMooreStep
  by_cases hc0 : c = 0
  · subst hc0
    simp only [↓reduceIte, BoyerMooreInv, List.length_append, List.length_singleton]
    refine ⟨by omega, ?_, ?_⟩
    · intro x hx
      have hax : a = x := Option.some.inj hx
      subst hax
      rw [count_append, count_singleton]
      simp only [↓reduceIte]
      by_cases hca : cand = some a
      · have h := hEq a hca
        omega
      · have h := hNe a hca
        omega
    · intro x hx
      have hax : a ≠ x := fun h => hx (congrArg some h)
      rw [count_append, count_singleton]
      simp only [hax, ↓reduceIte]
      by_cases hcx : cand = some x
      · have h := hEq x hcx
        omega
      · have h := hNe x hcx
        omega
  · simp only [hc0, ↓reduceIte]
    by_cases hca : cand = some a
    · simp only [hca, ↓reduceIte, BoyerMooreInv, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        have hax : a = x := Option.some.inj hx
        subst hax
        rw [count_append, count_singleton]
        simp only [↓reduceIte]
        have h := hEq a hca
        omega
      · intro x hx
        have hax : a ≠ x := fun h => hx (congrArg some h)
        have hcx : cand ≠ some x := by
          intro h
          rw [hca] at h
          exact hx h
        rw [count_append, count_singleton]
        simp only [hax, ↓reduceIte]
        have h := hNe x hcx
        omega
    · simp only [hca, ↓reduceIte, BoyerMooreInv, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        have hax : a ≠ x := by
          intro h
          subst h
          exact hca hx
        rw [count_append, count_singleton]
        simp only [hax, ↓reduceIte]
        have h := hEq x hx
        omega
      · intro x hx
        rw [count_append, count_singleton]
        have h := hNe x hx
        by_cases hax : a = x
        · simp only [hax, ↓reduceIte]
          omega
        · simp only [hax, ↓reduceIte]
          omega

theorem boyerMoorePassAux_inv [DecidableEq α] :
    ∀ (rest pref : List α) (state : Option α × Nat),
      BoyerMooreInv pref state →
      BoyerMooreInv (pref ++ rest) (boyerMoorePassAux state rest)
  | [], pref, state, hinv => by
    simpa [boyerMoorePassAux] using hinv
  | x :: rest, pref, state, hinv => by
    simp only [boyerMoorePassAux]
    have hstep := boyerMooreInv_step x hinv
    have hrec := boyerMoorePassAux_inv rest (pref ++ [x]) (boyerMooreStep state x) hstep
    simpa [List.append_assoc] using hrec

/-- Main pairing/cancellation invariant for `boyerMoorePass xs`. -/
theorem boyerMoorePass_invariant [DecidableEq α] (xs : List α) :
    let (cand, c) := boyerMoorePass xs
    c ≤ xs.length ∧
    ∀ x : α, 2 * count x xs ≤ xs.length + (if cand = some x then c else 0) := by
  have hinv := boyerMoorePassAux_inv xs [] (none, 0) boyerMooreInv_nil
  simp only [List.nil_append] at hinv
  change BoyerMooreInv xs (boyerMoorePass xs) at hinv
  rcases hpair : boyerMoorePass xs with ⟨cand, c⟩
  rw [hpair] at hinv
  rcases hinv with ⟨hcLen, hEq, hNe⟩
  refine ⟨hcLen, ?_⟩
  intro x
  by_cases hcx : cand = some x
  · simp only [hcx, ↓reduceIte]
    exact hEq x hcx
  · simp only [hcx, ↓reduceIte]
    have h := hNe x hcx
    omega

/-- Candidate Necessity: any strict majority element must be selected by the first pass. -/
theorem boyerMooreCandidate_of_majority [DecidableEq α] (xs : List α) (m : α)
    (hmaj : 2 * count m xs > xs.length) :
    boyerMooreCandidate xs = some m := by
  have hinv := boyerMoorePassAux_inv xs [] (none, 0) boyerMooreInv_nil
  simp only [List.nil_append] at hinv
  change BoyerMooreInv xs (boyerMoorePass xs) at hinv
  unfold boyerMooreCandidate
  rcases hpair : boyerMoorePass xs with ⟨cand, c⟩
  rw [hpair] at hinv
  rcases hinv with ⟨_, hEq, hNe⟩
  by_cases hcm : cand = some m
  · have h := hEq m hcm
    have hcpos : c ≠ 0 := by omega
    simp [hcpos, hcm]
  · have h := hNe m hcm
    omega

/-- Strict majority elements are unique. -/
theorem majority_unique [DecidableEq α] (xs : List α) {m₁ m₂ : α}
    (h₁ : 2 * count m₁ xs > xs.length) (h₂ : 2 * count m₂ xs > xs.length) :
    m₁ = m₂ := by
  have hc₁ := boyerMooreCandidate_of_majority xs m₁ h₁
  have hc₂ := boyerMooreCandidate_of_majority xs m₂ h₂
  rw [hc₁] at hc₂
  exact Option.some.inj hc₂

/-- Full Soundness & Completeness of two-pass Boyer–Moore majority vote. -/
theorem boyerMooreMajority_iff [DecidableEq α] (xs : List α) (m : α) :
    boyerMooreMajority xs = some m ↔ 2 * count m xs > xs.length := by
  constructor
  · intro h
    unfold boyerMooreMajority at h
    cases hc : boyerMooreCandidate xs with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      split at h
      · rename_i hgt
        have hcm : c = m := Option.some.inj h
        subst hcm
        exact hgt
      · cases h
  · intro hmaj
    have hc := boyerMooreCandidate_of_majority xs m hmaj
    unfold boyerMooreMajority
    simp [hc, hmaj]

end Algorithms.BoyerMooreMajorityVote

#print axioms Algorithms.BoyerMooreMajorityVote.boyerMoorePass_invariant
#print axioms Algorithms.BoyerMooreMajorityVote.boyerMooreCandidate_of_majority
#print axioms Algorithms.BoyerMooreMajorityVote.majority_unique
#print axioms Algorithms.BoyerMooreMajorityVote.boyerMooreMajority_iff
