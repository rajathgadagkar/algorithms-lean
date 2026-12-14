namespace Algorithms.LongestCommonSubsequence

/-- `IsSubseq s xs` holds when `s` can be obtained from `xs` by deleting zero or more elements. -/
inductive IsSubseq {α : Type u} : List α → List α → Prop where
  | nil : IsSubseq [] []
  | skip {s xs : List α} (x : α) : IsSubseq s xs → IsSubseq s (x :: xs)
  | take {s xs : List α} (x : α) : IsSubseq s xs → IsSubseq (x :: s) (x :: xs)

/-- `IsCommonSubseq s xs ys` holds when `s` is a subsequence of both `xs` and `ys`. -/
def IsCommonSubseq {α : Type u} (s xs ys : List α) : Prop :=
  IsSubseq s xs ∧ IsSubseq s ys

/-- The empty list is a subsequence of every list. -/
theorem IsSubseq.nil_left {α : Type u} : ∀ (xs : List α), IsSubseq [] xs
  | [] => .nil
  | x :: xs => .skip x (IsSubseq.nil_left xs)

/-- Only the empty list is a subsequence of the empty list. -/
theorem IsSubseq.eq_nil_of_nil_right {α : Type u} {s : List α} (h : IsSubseq s []) : s = [] := by
  cases h
  rfl

/-- Dropping the head of a subsequence still yields a subsequence. -/
theorem IsSubseq.of_cons_left {α : Type u} {x : α} {s xs : List α}
    (h : IsSubseq (x :: s) xs) : IsSubseq s xs := by
  induction xs generalizing s with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | skip _ h' => exact .skip y (ih h')
    | take _ h' => exact .skip _ h'

/-- Classic Wagner–Fischer / Hirschberg dynamic programming recurrence for LCS length. -/
def lcsLen {α : Type u} [DecidableEq α] : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x = y then
      1 + lcsLen xs ys
    else
      max (lcsLen xs (y :: ys)) (lcsLen (x :: xs) ys)
termination_by xs ys => xs.length + ys.length

/-- Constructive DP witness extraction producing an actual longest common subsequence. -/
def lcsSeq {α : Type u} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x = y then
      x :: lcsSeq xs ys
    else
      let s1 := lcsSeq xs (y :: ys)
      let s2 := lcsSeq (x :: xs) ys
      if s1.length ≥ s2.length then s1 else s2
termination_by xs ys => xs.length + ys.length

/-- Optimal substructure (matching heads): when `x = y`, `lcsLen (x :: xs) (y :: ys) = 1 + lcsLen xs ys`. -/
theorem lcsLen_cons_eq {α : Type u} [DecidableEq α] {x y : α} (xs ys : List α) (h : x = y) :
    lcsLen (x :: xs) (y :: ys) = 1 + lcsLen xs ys := by
  simp [lcsLen, h]

/-- Optimal substructure (mismatching heads): when `x ≠ y`, `lcsLen` takes the maximum of dropping either head. -/
theorem lcsLen_cons_ne {α : Type u} [DecidableEq α] {x y : α} (xs ys : List α) (h : x ≠ y) :
    lcsLen (x :: xs) (y :: ys) = max (lcsLen xs (y :: ys)) (lcsLen (x :: xs) ys) := by
  simp [lcsLen, h]

/-- The extracted witness `lcsSeq xs ys` has length exactly `lcsLen xs ys`. -/
theorem lcsSeq_length {α : Type u} [DecidableEq α] (xs ys : List α) :
    (lcsSeq xs ys).length = lcsLen xs ys := by
  match xs, ys with
  | [], _ => simp [lcsSeq, lcsLen]
  | _ :: _, [] => simp [lcsSeq, lcsLen]
  | x :: xs, y :: ys =>
    simp only [lcsSeq, lcsLen]
    split
    · simp only [List.length_cons]
      have ih := lcsSeq_length xs ys
      omega
    · have ih1 := lcsSeq_length xs (y :: ys)
      have ih2 := lcsSeq_length (x :: xs) ys
      split <;> omega
termination_by xs.length + ys.length

/-- The extracted witness `lcsSeq xs ys` is a subsequence of `xs`. -/
theorem lcsSeq_subseq_left {α : Type u} [DecidableEq α] (xs ys : List α) :
    IsSubseq (lcsSeq xs ys) xs := by
  match xs, ys with
  | [], _ =>
    simp only [lcsSeq]
    exact .nil
  | x :: xs, [] =>
    simp only [lcsSeq]
    exact IsSubseq.nil_left (x :: xs)
  | x :: xs, y :: ys =>
    simp only [lcsSeq]
    split
    · exact .take x (lcsSeq_subseq_left xs ys)
    · split
      · exact .skip x (lcsSeq_subseq_left xs (y :: ys))
      · exact lcsSeq_subseq_left (x :: xs) ys
termination_by xs.length + ys.length

/-- The extracted witness `lcsSeq xs ys` is a subsequence of `ys`. -/
theorem lcsSeq_subseq_right {α : Type u} [DecidableEq α] (xs ys : List α) :
    IsSubseq (lcsSeq xs ys) ys := by
  match xs, ys with
  | [], ys =>
    simp only [lcsSeq]
    exact IsSubseq.nil_left ys
  | _ :: _, [] =>
    simp only [lcsSeq]
    exact .nil
  | x :: xs, y :: ys =>
    simp only [lcsSeq]
    split
    · rename_i hxy
      subst hxy
      exact .take x (lcsSeq_subseq_right xs ys)
    · split
      · exact lcsSeq_subseq_right xs (y :: ys)
      · exact .skip y (lcsSeq_subseq_right (x :: xs) ys)
termination_by xs.length + ys.length

/-- Soundness of `lcsSeq`: it is a common subsequence of `xs` and `ys` of length `lcsLen xs ys`. -/
theorem lcsSeq_sound {α : Type u} [DecidableEq α] (xs ys : List α) :
    IsCommonSubseq (lcsSeq xs ys) xs ys ∧ (lcsSeq xs ys).length = lcsLen xs ys :=
  ⟨⟨lcsSeq_subseq_left xs ys, lcsSeq_subseq_right xs ys⟩, lcsSeq_length xs ys⟩

/-- Optimality of `lcsLen`: every common subsequence of `xs` and `ys` has length at most `lcsLen xs ys`. -/
theorem lcsLen_optimal {α : Type u} [DecidableEq α] (xs ys s : List α)
    (hx : IsSubseq s xs) (hy : IsSubseq s ys) :
    s.length ≤ lcsLen xs ys := by
  match xs, ys with
  | [], _ =>
    have hs := IsSubseq.eq_nil_of_nil_right hx
    subst hs
    simp [lcsLen]
  | _ :: _, [] =>
    have hs := IsSubseq.eq_nil_of_nil_right hy
    subst hs
    simp [lcsLen]
  | x :: xs, y :: ys =>
    simp only [lcsLen]
    split
    · rename_i hxy
      cases hx with
      | take _ hx' =>
        cases hy with
        | take _ hy' =>
          have ih := lcsLen_optimal xs ys _ hx' hy'
          simp only [List.length_cons]
          omega
        | skip _ hy' =>
          have hy'' := IsSubseq.of_cons_left hy'
          have ih := lcsLen_optimal xs ys _ hx' hy''
          simp only [List.length_cons]
          omega
      | skip _ hx' =>
        cases hy with
        | take _ hy' =>
          have hx'' := IsSubseq.of_cons_left hx'
          have ih := lcsLen_optimal xs ys _ hx'' hy'
          simp only [List.length_cons]
          omega
        | skip _ hy' =>
          have ih := lcsLen_optimal xs ys _ hx' hy'
          omega
    · rename_i hne
      cases hx with
      | skip _ hx' =>
        have ih := lcsLen_optimal xs (y :: ys) s hx' hy
        omega
      | take _ hx' =>
        cases hy with
        | skip _ hy' =>
          have ih := lcsLen_optimal (x :: xs) ys _ (.take x hx') hy'
          omega
        | take _ _ =>
          exact absurd rfl hne
termination_by xs.length + ys.length

/-- Full correctness of the LCS dynamic programming algorithm: soundness and optimality. -/
theorem lcs_correct {α : Type u} [DecidableEq α] (xs ys : List α) :
    IsSubseq (lcsSeq xs ys) xs ∧
    IsSubseq (lcsSeq xs ys) ys ∧
    (lcsSeq xs ys).length = lcsLen xs ys ∧
    (∀ s, IsSubseq s xs → IsSubseq s ys → s.length ≤ lcsLen xs ys) :=
  ⟨lcsSeq_subseq_left xs ys,
   lcsSeq_subseq_right xs ys,
   lcsSeq_length xs ys,
   fun s hx hy => lcsLen_optimal xs ys s hx hy⟩

#print axioms lcsLen_cons_eq
#print axioms lcsLen_cons_ne
#print axioms lcsSeq_sound
#print axioms lcsLen_optimal
#print axioms lcs_correct

end Algorithms.LongestCommonSubsequence
