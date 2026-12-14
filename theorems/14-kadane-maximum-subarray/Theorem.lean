namespace Algorithms.KadaneMaximumSubarray

/-- Sum of all elements in a list of integers. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append : ∀ (xs ys : List Int), sumList (xs ++ ys) = sumList xs + sumList ys
  | [], ys => by simp [sumList]
  | x :: xs, ys => by
    simp only [List.cons_append, sumList]
    rw [sumList_append xs ys]
    omega

/-- `IsSuffix suf xs` holds when `suf` is a contiguous suffix of `xs`. -/
def IsSuffix (suf xs : List Int) : Prop :=
  ∃ pre : List Int, xs = pre ++ suf

/-- `IsSubarray sub xs` holds when `sub` is a contiguous subarray of `xs`. -/
def IsSubarray (sub xs : List Int) : Prop :=
  ∃ pre suf : List Int, xs = pre ++ sub ++ suf

/-- Every list is either empty or of the form `init ++ [last]`. -/
theorem list_eq_nil_or_snoc {α : Type u} : ∀ (l : List α), l = [] ∨ ∃ init a, l = init ++ [a]
  | [] => Or.inl rfl
  | x :: xs =>
    match list_eq_nil_or_snoc xs with
    | Or.inl h => Or.inr ⟨[], x, by simp [h]⟩
    | Or.inr ⟨init, a, h⟩ => Or.inr ⟨x :: init, a, by simp [h]⟩

/-- Injectivity of appending a single element on the right. -/
theorem append_singleton_inj {α : Type u} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  injection hrev with hab hxsys
  exact ⟨by simpa using congrArg List.reverse hxsys, hab⟩

/-- Characterization of suffixes of `xs ++ [x]`. -/
theorem isSuffix_append_singleton {suf xs : List Int} {x : Int}
    (h : IsSuffix suf (xs ++ [x])) :
    suf = [] ∨ ∃ suf', IsSuffix suf' xs ∧ suf = suf' ++ [x] := by
  rcases h with ⟨pre, hpre⟩
  rcases list_eq_nil_or_snoc suf with rfl | ⟨suf', a, rfl⟩
  · exact Or.inl rfl
  · rw [← List.append_assoc] at hpre
    obtain ⟨hxs, hxa⟩ := append_singleton_inj hpre
    subst hxa
    exact Or.inr ⟨suf', ⟨pre, hxs⟩, rfl⟩

/-- Characterization of subarrays of `xs ++ [x]`. -/
theorem isSubarray_append_singleton {sub xs : List Int} {x : Int}
    (h : IsSubarray sub (xs ++ [x])) :
    IsSubarray sub xs ∨ IsSuffix sub (xs ++ [x]) := by
  rcases h with ⟨pre, suf, hps⟩
  rcases list_eq_nil_or_snoc suf with rfl | ⟨suf', a, rfl⟩
  · right
    exact ⟨pre, by simpa using hps⟩
  · left
    rw [← List.append_assoc] at hps
    obtain ⟨hxs, _⟩ := append_singleton_inj hps
    exact ⟨pre, suf', hxs⟩

/-- Every suffix of `xs` is a contiguous subarray of `xs`. -/
theorem IsSuffix.toSubarray {suf xs : List Int} (h : IsSuffix suf xs) : IsSubarray suf xs := by
  rcases h with ⟨pre, hpre⟩
  exact ⟨pre, [], by simpa using hpre⟩

/-- Every subarray of `xs` remains a subarray of `xs ++ [x]`. -/
theorem IsSubarray.append_right {sub xs : List Int} (x : Int) (h : IsSubarray sub xs) :
    IsSubarray sub (xs ++ [x]) := by
  rcases h with ⟨pre, suf, hps⟩
  exact ⟨pre, suf ++ [x], by simp [hps, List.append_assoc]⟩

/-- The empty list is a suffix of any list. -/
theorem isSuffix_nil (xs : List Int) : IsSuffix [] xs :=
  ⟨xs, by simp⟩

/-- Appending `x` to a suffix of `xs` yields a suffix of `xs ++ [x]`. -/
theorem IsSuffix.snoc {suf xs : List Int} (x : Int) (h : IsSuffix suf xs) :
    IsSuffix (suf ++ [x]) (xs ++ [x]) := by
  rcases h with ⟨pre, hpre⟩
  exact ⟨pre, by simp [hpre, List.append_assoc]⟩

/-- Single step of Kadane's linear-time algorithm maintaining `(bestEndingHere, bestSoFar)`
    with empty subarrays allowed (sum ≥ 0). -/
def kadaneStep (state : Int × Int) (x : Int) : Int × Int :=
  let cur := max 0 (state.1 + x)
  let best := max state.2 cur
  (cur, best)

/-- Tail-recursive single-pass scan for Kadane's algorithm. -/
def kadaneAux : Int × Int → List Int → Int × Int
  | state, [] => state
  | state, x :: xs => kadaneAux (kadaneStep state x) xs

/-- Kadane's O(n) maximum contiguous subarray sum algorithm (empty subarray permitted, sum ≥ 0). -/
def kadane (xs : List Int) : Int :=
  (kadaneAux (0, 0) xs).2

/-- Loop invariant for Kadane's algorithm on the processed prefix `pref`:
    - `cur` is the maximum suffix sum of `pref` (attained and upper bound),
    - `best` is the maximum contiguous subarray sum of `pref` (attained and upper bound). -/
structure KadaneInv (pref : List Int) (state : Int × Int) : Prop where
  cur_attained : ∃ suf, IsSuffix suf pref ∧ sumList suf = state.1
  cur_upper : ∀ suf, IsSuffix suf pref → sumList suf ≤ state.1
  best_attained : ∃ sub, IsSubarray sub pref ∧ sumList sub = state.2
  best_upper : ∀ sub, IsSubarray sub pref → sumList sub ≤ state.2

/-- Base case: `(0, 0)` satisfies `KadaneInv []`. -/
theorem kadaneInv_nil : KadaneInv [] (0, 0) where
  cur_attained := ⟨[], isSuffix_nil [], rfl⟩
  cur_upper := by
    intro suf ⟨pre, hpre⟩
    have : suf = [] := by
      cases pre <;> cases suf <;> simp at hpre ⊢
    subst this
    exact Int.le_refl 0
  best_attained := ⟨[], ⟨[], [], rfl⟩, rfl⟩
  best_upper := by
    intro sub ⟨pre, suf, hps⟩
    have : sub = [] := by
      cases pre <;> cases sub <;> simp at hps ⊢
    subst this
    exact Int.le_refl 0

/-- Inductive step: `kadaneStep` preserves `KadaneInv` when extending `pref` by `x`. -/
theorem kadaneInv_step {pref : List Int} {state : Int × Int} (hinv : KadaneInv pref state) (x : Int) :
    KadaneInv (pref ++ [x]) (kadaneStep state x) := by
  have hcur_att : ∃ suf, IsSuffix suf (pref ++ [x]) ∧ sumList suf = max 0 (state.1 + x) := by
    by_cases hle : 0 ≤ state.1 + x
    · rcases hinv.cur_attained with ⟨suf, hsuf, hsum⟩
      refine ⟨suf ++ [x], hsuf.snoc x, ?_⟩
      rw [sumList_append, hsum]
      simp only [sumList]
      omega
    · refine ⟨[], isSuffix_nil (pref ++ [x]), ?_⟩
      simp only [sumList]
      omega
  have hcur_up : ∀ suf, IsSuffix suf (pref ++ [x]) → sumList suf ≤ max 0 (state.1 + x) := by
    intro suf hsuf
    rcases isSuffix_append_singleton hsuf with rfl | ⟨suf', hsuf', rfl⟩
    · simp only [sumList]
      omega
    · have hle := hinv.cur_upper suf' hsuf'
      rw [sumList_append]
      simp only [sumList]
      omega
  refine {
    cur_attained := hcur_att
    cur_upper := hcur_up
    best_attained := ?_
    best_upper := ?_
  }
  · simp only [kadaneStep]
    by_cases hle : state.2 ≤ max 0 (state.1 + x)
    · rcases hcur_att with ⟨suf, hsuf, hsum⟩
      refine ⟨suf, hsuf.toSubarray, ?_⟩
      omega
    · rcases hinv.best_attained with ⟨sub, hsub, hsum⟩
      refine ⟨sub, hsub.append_right x, ?_⟩
      omega
  · intro sub hsub
    simp only [kadaneStep]
    rcases isSubarray_append_singleton hsub with hprev | hsuf
    · have hle := hinv.best_upper sub hprev
      omega
    · have hle := hcur_up sub hsuf
      omega

/-- Preservation of `KadaneInv` across the remaining suffix `rest`. -/
theorem kadaneAux_inv : ∀ (rest pref : List Int) (state : Int × Int),
    KadaneInv pref state → KadaneInv (pref ++ rest) (kadaneAux state rest)
  | [], pref, state, hinv => by
    simpa [kadaneAux] using hinv
  | x :: rest, pref, state, hinv => by
    have hstep := kadaneInv_step hinv x
    have hrec := kadaneAux_inv rest (pref ++ [x]) (kadaneStep state x) hstep
    simpa [kadaneAux, List.append_assoc] using hrec

/-- Main Theorem (Kadane's Algorithm Optimality):
    For any list `xs : List Int`, `kadane xs` is both attained by an actual contiguous
    subarray of `xs` and is an upper bound on the sum of every contiguous subarray of `xs`. -/
theorem kadane_optimal (xs : List Int) :
    (∃ sub, IsSubarray sub xs ∧ sumList sub = kadane xs) ∧
    (∀ sub, IsSubarray sub xs → sumList sub ≤ kadane xs) := by
  have hinv := kadaneAux_inv xs [] (0, 0) kadaneInv_nil
  simp only [List.nil_append] at hinv
  exact ⟨hinv.best_attained, hinv.best_upper⟩

/-- Corollary: `kadane xs` is always nonnegative (since the empty subarray has sum 0). -/
theorem kadane_nonneg (xs : List Int) : 0 ≤ kadane xs := by
  have ⟨_, hup⟩ := kadane_optimal xs
  have hnil : IsSubarray [] xs := ⟨[], xs, by simp⟩
  have h := hup [] hnil
  simpa [sumList] using h

#print axioms kadaneInv_step
#print axioms kadane_optimal
#print axioms kadane_nonneg

end Algorithms.KadaneMaximumSubarray
