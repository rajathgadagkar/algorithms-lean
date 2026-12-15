namespace Algorithms.AhoCorasick

/-- `IsPrefix u v` means `u` is a prefix of `v`. -/
def IsPrefix {α : Type} (u v : List α) : Prop :=
  ∃ r, u ++ r = v

/-- `IsSuffix u v` means `u` is a suffix of `v`. -/
def IsSuffix {α : Type} (u v : List α) : Prop :=
  ∃ l, l ++ u = v

/-- `IsProperSuffix u v` means `u` is a strictly shorter suffix of `v`. -/
def IsProperSuffix {α : Type} (u v : List α) : Prop :=
  IsSuffix u v ∧ u.length < v.length

/-- Computable prefix test. -/
def isPrefixBool {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => decide (a = b) && isPrefixBool u v

theorem isPrefixBool_eq_true_iff {α : Type} [DecidableEq α] :
    ∀ (u v : List α), isPrefixBool u v = true ↔ IsPrefix u v
  | [], v => by
    simp only [isPrefixBool, IsPrefix]
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => trivial⟩
  | _ :: _, [] => by
    simp only [isPrefixBool, IsPrefix]
    constructor
    · intro h; cases h
    · rintro ⟨r, hr⟩; cases hr
  | a :: u, b :: v => by
    simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, isPrefixBool_eq_true_iff, IsPrefix]
    constructor
    · rintro ⟨hab, r, hr⟩
      subst hab
      exact ⟨r, by simp [hr]⟩
    · rintro ⟨r, hr⟩
      simp only [List.cons_append, List.cons.injEq] at hr
      exact ⟨hr.1, r, hr.2⟩

/-- The set of automaton states for dictionary `D`: the empty root `[]` together
with all prefixes of patterns in `D`. -/
def IsState {α : Type} (D : List (List α)) (u : List α) : Prop :=
  u = [] ∨ ∃ P ∈ D, IsPrefix u P

/-- Computable state membership test. -/
def isStateBool {α : Type} [DecidableEq α] (D : List (List α)) (u : List α) : Bool :=
  u.isEmpty || D.any (isPrefixBool u)

theorem isStateBool_eq_true_iff {α : Type} [DecidableEq α] (D : List (List α)) (u : List α) :
    isStateBool D u = true ↔ IsState D u := by
  cases u with
  | nil => simp [isStateBool, IsState]
  | cons a u' =>
    simp [isStateBool, IsState, isPrefixBool_eq_true_iff]

theorem isState_nil {α : Type} (D : List (List α)) : IsState D [] :=
  Or.inl rfl

theorem isState_of_mem {α : Type} {D : List (List α)} {P : List α} (hP : P ∈ D) :
    IsState D P :=
  Or.inr ⟨P, hP, [], by simp⟩

theorem isState_prefix_closed {α : Type} {D : List (List α)} {u v : List α}
    (hv : IsState D v) (hpre : IsPrefix u v) : IsState D u := by
  rcases hpre with ⟨r, hr⟩
  rcases hv with rfl | ⟨P, hP, s, hs⟩
  · have hu : u = [] := by
      cases u with
      | nil => rfl
      | cons _ _ => cases hr
    exact Or.inl hu
  · refine Or.inr ⟨P, hP, r ++ s, ?_⟩
    rw [← List.append_assoc, hr, hs]

theorem isSuffix_refl {α : Type} (u : List α) : IsSuffix u u :=
  ⟨[], rfl⟩

theorem isSuffix_nil {α : Type} (u : List α) : IsSuffix [] u :=
  ⟨u, by simp⟩

theorem isSuffix_trans {α : Type} {u v w : List α}
    (h1 : IsSuffix u v) (h2 : IsSuffix v w) : IsSuffix u w := by
  rcases h1 with ⟨l1, h1⟩
  rcases h2 with ⟨l2, h2⟩
  exact ⟨l2 ++ l1, by rw [List.append_assoc, h1, h2]⟩

theorem isSuffix_length_le {α : Type} {u v : List α} (h : IsSuffix u v) :
    u.length ≤ v.length := by
  rcases h with ⟨l, rfl⟩
  simp

theorem isSuffix_antisymm {α : Type} {u v : List α}
    (h1 : IsSuffix u v) (h2 : IsSuffix v u) : u = v := by
  rcases h1 with ⟨l, hl⟩
  have hlen : u.length = v.length := Nat.le_antisymm (isSuffix_length_le ⟨l, hl⟩) (isSuffix_length_le h2)
  have hl0 : l.length = 0 := by
    have := congrArg List.length hl
    simp at this
    omega
  cases l with
  | nil => simpa using hl
  | cons _ _ => simp at hl0

theorem isSuffix_cons_cases {α : Type} {u w : List α} {a : α}
    (h : IsSuffix u (a :: w)) : u = a :: w ∨ IsSuffix u w := by
  rcases h with ⟨l, hl⟩
  cases l with
  | nil => exact Or.inl (by simpa using hl)
  | cons b l' =>
    simp only [List.cons_append, List.cons.injEq] at hl
    exact Or.inr ⟨l', hl.2⟩

theorem isProperSuffix_cons_iff {α : Type} {u w : List α} {a : α} :
    IsProperSuffix u (a :: w) ↔ IsSuffix u w := by
  constructor
  · rintro ⟨hsuf, hlt⟩
    rcases isSuffix_cons_cases hsuf with rfl | h
    · exact False.elim (Nat.lt_irrefl _ hlt)
    · exact h
  · intro hsuf
    rcases hsuf with ⟨l, hl⟩
    refine ⟨⟨a :: l, by simp [hl]⟩, ?_⟩
    have := congrArg List.length hl
    simp at this ⊢
    omega

theorem list_eq_nil_or_snoc {α : Type} :
    ∀ (v : List α), v = [] ∨ ∃ v' d, v = v' ++ [d]
  | [] => Or.inl rfl
  | a :: v =>
    match list_eq_nil_or_snoc v with
    | Or.inl hv => Or.inr ⟨[], a, by simp [hv]⟩
    | Or.inr ⟨v', d, hv⟩ => Or.inr ⟨a :: v', d, by simp [hv]⟩

theorem isSuffix_append_singleton_cases {α : Type} {v T : List α} {c : α}
    (h : IsSuffix v (T ++ [c])) : v = [] ∨ ∃ v', v = v' ++ [c] ∧ IsSuffix v' T := by
  rcases h with ⟨l, hl⟩
  rcases list_eq_nil_or_snoc v with rfl | ⟨v', d, rfl⟩
  · exact Or.inl rfl
  · right
    rw [← List.append_assoc] at hl
    have hlen : (l ++ v').length = T.length := by
      have := congrArg List.length hl
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    have h1 := List.append_inj hl hlen
    have hdc : d = c := by simpa using h1.2
    exact ⟨v', by rw [hdc], ⟨l, h1.1⟩⟩

/-- Computes the longest suffix of `w` that belongs to `States(D)`. -/
def longestSuffixState {α : Type} [DecidableEq α] (D : List (List α)) : List α → List α
  | [] => []
  | a :: w => if isStateBool D (a :: w) then a :: w else longestSuffixState D w

theorem longestSuffixState_isState {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ w : List α, IsState D (longestSuffixState D w)
  | [] => isState_nil D
  | a :: w => by
    unfold longestSuffixState
    by_cases h : isStateBool D (a :: w) = true
    · simp only [h, ↓reduceIte]
      exact (isStateBool_eq_true_iff D (a :: w)).mp h
    · simp only [h]
      exact longestSuffixState_isState D w

theorem longestSuffixState_isSuffix {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ w : List α, IsSuffix (longestSuffixState D w) w
  | [] => isSuffix_refl []
  | a :: w => by
    unfold longestSuffixState
    by_cases h : isStateBool D (a :: w) = true
    · simp only [h, ↓reduceIte]
      exact isSuffix_refl (a :: w)
    · simp only [h]
      exact isSuffix_trans (longestSuffixState_isSuffix D w) ⟨[a], rfl⟩

theorem longestSuffixState_length_le {α : Type} [DecidableEq α] (D : List (List α)) (w : List α) :
    (longestSuffixState D w).length ≤ w.length :=
  isSuffix_length_le (longestSuffixState_isSuffix D w)

theorem longestSuffixState_maximal {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ (w v : List α), IsSuffix v w → IsState D v → IsSuffix v (longestSuffixState D w)
  | [], v, hsuf, _ => hsuf
  | a :: w, v, hsuf, hst => by
    unfold longestSuffixState
    by_cases h : isStateBool D (a :: w) = true
    · simp only [h, ↓reduceIte]
      exact hsuf
    · simp only [h]
      rcases isSuffix_cons_cases hsuf with rfl | hvw
      · exfalso
        exact h ((isStateBool_eq_true_iff D (a :: w)).mpr hst)
      · exact longestSuffixState_maximal D w v hvw hst

theorem longestSuffixState_eq_of_spec {α : Type} [DecidableEq α] (D : List (List α))
    {w q : List α} (hst : IsState D q) (hsuf : IsSuffix q w)
    (hmax : ∀ v, IsSuffix v w → IsState D v → IsSuffix v q) :
    q = longestSuffixState D w :=
  isSuffix_antisymm (longestSuffixState_maximal D w q hsuf hst)
    (hmax _ (longestSuffixState_isSuffix D w) (longestSuffixState_isState D w))

/-- The Aho–Corasick failure link: maps `u` to the longest proper suffix of `u`
that belongs to `States(D)` (and maps `[]` to `[]`). -/
def fail {α : Type} [DecidableEq α] (D : List (List α)) : List α → List α
  | [] => []
  | _ :: w => longestSuffixState D w

theorem fail_isState {α : Type} [DecidableEq α] (D : List (List α)) (u : List α) :
    IsState D (fail D u) := by
  cases u with
  | nil => exact isState_nil D
  | cons _ w => exact longestSuffixState_isState D w

theorem fail_isSuffix {α : Type} [DecidableEq α] (D : List (List α)) (u : List α) :
    IsSuffix (fail D u) u := by
  cases u with
  | nil => exact isSuffix_refl []
  | cons a w => exact isSuffix_trans (longestSuffixState_isSuffix D w) ⟨[a], rfl⟩

theorem fail_isProperSuffix {α : Type} [DecidableEq α] (D : List (List α)) {u : List α}
    (hne : u ≠ []) : IsProperSuffix (fail D u) u := by
  cases u with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
    rw [fail, isProperSuffix_cons_iff]
    exact longestSuffixState_isSuffix D w

theorem fail_maximal {α : Type} [DecidableEq α] (D : List (List α)) {u v : List α}
    (hprop : IsProperSuffix v u) (hst : IsState D v) : IsSuffix v (fail D u) := by
  cases u with
  | nil =>
    have := hprop.2
    simp at this
  | cons a w =>
    rw [isProperSuffix_cons_iff] at hprop
    exact longestSuffixState_maximal D w v hprop hst

/-- The Aho–Corasick transition function: follows `fail` links from `q` until
`q ++ [c]` is a state (or reaches `[]`). -/
def step {α : Type} [DecidableEq α] (D : List (List α)) (q : List α) (c : α) : List α :=
  if isStateBool D (q ++ [c]) then
    q ++ [c]
  else
    match q with
    | [] => []
    | _ :: w => step D (longestSuffixState D w) c
termination_by q.length
decreasing_by
  have h := longestSuffixState_length_le D w
  simp only [List.length_cons]
  omega

/-- Runs the Aho–Corasick automaton on text `T` starting from the root state `[]`. -/
def run {α : Type} [DecidableEq α] (D : List (List α)) (T : List α) : List α :=
  T.foldl (step D) []

theorem step_eq_longestSuffixState {α : Type} [DecidableEq α] (D : List (List α)) (c : α) :
    ∀ (n : Nat) (q : List α), q.length ≤ n → step D q c = longestSuffixState D (q ++ [c])
  | 0, q, hlen => by
    cases q with
    | nil =>
      rw [step.eq_def]
      by_cases h : isStateBool D [c] = true
      · simp [longestSuffixState, h]
      · simp [longestSuffixState, h]
    | cons _ _ => simp at hlen
  | n + 1, q, hlen => by
    rw [step.eq_def]
    by_cases h : isStateBool D (q ++ [c]) = true
    · simp only [h, ↓reduceIte]
      apply longestSuffixState_eq_of_spec D
      · exact (isStateBool_eq_true_iff D (q ++ [c])).mp h
      · exact isSuffix_refl (q ++ [c])
      · intro v hsuf _; exact hsuf
    · rw [ite_eq_right h]
      cases q with
      | nil =>
        simp only [List.nil_append] at h ⊢
        simp [longestSuffixState, h]
      | cons a w =>
        dsimp only
        have hlen' : (longestSuffixState D w).length ≤ n := by
          have := longestSuffixState_length_le D w
          simp at hlen
          omega
        rw [step_eq_longestSuffixState D c n (longestSuffixState D w) hlen']
        apply longestSuffixState_eq_of_spec D
        · exact longestSuffixState_isState D (longestSuffixState D w ++ [c])
        · rcases longestSuffixState_isSuffix D w with ⟨l1, hl1⟩
          rcases longestSuffixState_isSuffix D (longestSuffixState D w ++ [c]) with ⟨l2, hl2⟩
          refine ⟨a :: (l1 ++ l2), ?_⟩
          simp only [List.cons_append, List.append_assoc, hl2]
          rw [← List.append_assoc, hl1]
        · intro v hsuf hst
          apply longestSuffixState_maximal D (longestSuffixState D w ++ [c]) v _ hst
          rcases isSuffix_append_singleton_cases hsuf with rfl | ⟨v', rfl, hv'⟩
          · exact isSuffix_nil _
          · have hv'ne : v' ≠ a :: w := by
              intro heq
              subst heq
              exact h ((isStateBool_eq_true_iff D (a :: w ++ [c])).mpr hst)
            rcases isSuffix_cons_cases hv' with heq | hv'w
            · exact False.elim (hv'ne heq)
            · have hv'st : IsState D v' := isState_prefix_closed hst ⟨[c], rfl⟩
              have hv'fail : IsSuffix v' (longestSuffixState D w) :=
                longestSuffixState_maximal D w v' hv'w hv'st
              rcases hv'fail with ⟨l, hl⟩
              exact ⟨l, by rw [← List.append_assoc, hl]⟩

theorem longestSuffixState_append_singleton {α : Type} [DecidableEq α] (D : List (List α))
    (T : List α) (c : α) :
    longestSuffixState D (longestSuffixState D T ++ [c]) = longestSuffixState D (T ++ [c]) := by
  apply longestSuffixState_eq_of_spec D
  · exact longestSuffixState_isState D (longestSuffixState D T ++ [c])
  · rcases longestSuffixState_isSuffix D T with ⟨l1, hl1⟩
    rcases longestSuffixState_isSuffix D (longestSuffixState D T ++ [c]) with ⟨l2, hl2⟩
    refine ⟨l1 ++ l2, ?_⟩
    rw [List.append_assoc, hl2, ← List.append_assoc, hl1]
  · intro v hsuf hst
    apply longestSuffixState_maximal D (longestSuffixState D T ++ [c]) v _ hst
    rcases isSuffix_append_singleton_cases hsuf with rfl | ⟨v', rfl, hv'⟩
    · exact isSuffix_nil _
    · have hv'st : IsState D v' := isState_prefix_closed hst ⟨[c], rfl⟩
      have hv'max : IsSuffix v' (longestSuffixState D T) :=
        longestSuffixState_maximal D T v' hv' hv'st
      rcases hv'max with ⟨l, hl⟩
      exact ⟨l, by rw [← List.append_assoc, hl]⟩

theorem foldl_step_eq_longestSuffixState {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ (T P : List α), T.foldl (step D) (longestSuffixState D P) = longestSuffixState D (P ++ T)
  | [], P => by simp
  | c :: T, P => by
    simp only [List.foldl_cons]
    rw [step_eq_longestSuffixState D c (longestSuffixState D P).length _ (Nat.le_refl _)]
    rw [longestSuffixState_append_singleton D P c]
    rw [foldl_step_eq_longestSuffixState D T (P ++ [c])]
    simp [List.append_assoc]

/-- **Theorem 1a (Longest-Suffix State Equation):** After reading text `T`,
`run D T` equals the unique longest suffix of `T` in `States(D)`. -/
theorem run_eq_longestSuffixState {α : Type} [DecidableEq α] (D : List (List α)) (T : List α) :
    run D T = longestSuffixState D T := by
  have h := foldl_step_eq_longestSuffixState D T []
  simpa [run, longestSuffixState] using h

/-- **Theorem 1b (Longest-Suffix State Invariant):** `run D T` is a state, is a suffix of `T`,
and contains every suffix of `T` belonging to `States(D)` as a suffix (hence is the unique longest). -/
theorem run_longest_suffix_invariant {α : Type} [DecidableEq α] (D : List (List α)) (T : List α) :
    IsState D (run D T) ∧
    IsSuffix (run D T) T ∧
    (∀ v, IsSuffix v T → IsState D v → IsSuffix v (run D T) ∧ v.length ≤ (run D T).length) := by
  rw [run_eq_longestSuffixState]
  refine ⟨longestSuffixState_isState D T, longestSuffixState_isSuffix D T, fun v hsuf hst => ?_⟩
  have h := longestSuffixState_maximal D T v hsuf hst
  exact ⟨h, isSuffix_length_le h⟩

/-- Iterates the failure link `fail D` exactly `n` times starting from state `q`. -/
def failIter {α : Type} [DecidableEq α] (D : List (List α)) : Nat → List α → List α
  | 0, q => q
  | n + 1, q => failIter D n (fail D q)

/-- `InFailChain D q u` holds iff `u` lies on the iterated `fail`-chain starting from `q`. -/
def InFailChain {α : Type} [DecidableEq α] (D : List (List α)) (q u : List α) : Prop :=
  ∃ n : Nat, failIter D n q = u

theorem failIter_isSuffix {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ (n : Nat) (q : List α), IsSuffix (failIter D n q) q
  | 0, q => isSuffix_refl q
  | n + 1, q => isSuffix_trans (failIter_isSuffix D n (fail D q)) (fail_isSuffix D q)

theorem inFailChain_of_isSuffix_aux {α : Type} [DecidableEq α] (D : List (List α)) :
    ∀ (m : Nat) (q u : List α), q.length ≤ m → IsState D u → IsSuffix u q → InFailChain D q u
  | 0, q, u, hlen, _, hsuf => by
    cases q with
    | nil =>
      have hu : u = [] := by
        rcases hsuf with ⟨l, hl⟩
        cases u with
        | nil => rfl
        | cons _ _ =>
          have := congrArg List.length hl
          simp at this
      exact ⟨0, hu.symm⟩
    | cons _ _ => simp at hlen
  | m + 1, q, u, hlen, hust, hsuf => by
    by_cases heq : q = u
    · exact ⟨0, heq⟩
    · have hne : q ≠ [] := by
        intro hq
        subst hq
        rcases hsuf with ⟨l, hl⟩
        cases u with
        | nil => exact heq rfl
        | cons _ _ =>
          have := congrArg List.length hl
          simp at this
      have hlt : u.length < q.length := by
        have hle := isSuffix_length_le hsuf
        by_cases hlenEq : u.length = q.length
        · exfalso
          rcases hsuf with ⟨l, hl⟩
          have hl0 : l.length = 0 := by
            have := congrArg List.length hl
            simp at this
            omega
          cases l with
          | nil => exact heq (by simpa using hl.symm)
          | cons _ _ => simp at hl0
        · omega
      have hsufFail : IsSuffix u (fail D q) := fail_maximal D ⟨hsuf, hlt⟩ hust
      have hlenFail : (fail D q).length ≤ m := by
        have := (fail_isProperSuffix D hne).2
        omega
      rcases inFailChain_of_isSuffix_aux D m (fail D q) u hlenFail hust hsufFail with ⟨n, hn⟩
      exact ⟨n + 1, hn⟩

/-- **Fail-Chain Suffix Characterization:** A state `u` lies on the `fail`-chain of `q`
if and only if `u` is a suffix of `q`. -/
theorem inFailChain_iff_isSuffix {α : Type} [DecidableEq α] (D : List (List α))
    {q u : List α} (hu : IsState D u) :
    InFailChain D q u ↔ IsSuffix u q := by
  constructor
  · rintro ⟨n, rfl⟩
    exact failIter_isSuffix D n q
  · intro hsuf
    exact inFailChain_of_isSuffix_aux D q.length q u (Nat.le_refl _) hu hsuf

/-- **Theorem 2 (Output-Chain Completeness):** A dictionary pattern `P ∈ D` matches
ending at the end of text `T` (i.e. `IsSuffix P T`) if and only if `P` lies on the
iterated `fail`-chain starting from `run D T`. -/
theorem output_chain_completeness {α : Type} [DecidableEq α] (D : List (List α))
    (T P : List α) (hP : P ∈ D) :
    IsSuffix P T ↔ InFailChain D (run D T) P := by
  have hPst : IsState D P := isState_of_mem hP
  have hinv := run_longest_suffix_invariant D T
  rw [inFailChain_iff_isSuffix D hPst]
  constructor
  · intro hsuf
    exact (hinv.2.2 P hsuf hPst).1
  · intro hsuf
    exact isSuffix_trans hsuf hinv.2.1

end Algorithms.AhoCorasick

#print axioms Algorithms.AhoCorasick.run_eq_longestSuffixState
#print axioms Algorithms.AhoCorasick.run_longest_suffix_invariant
#print axioms Algorithms.AhoCorasick.inFailChain_iff_isSuffix
#print axioms Algorithms.AhoCorasick.output_chain_completeness
