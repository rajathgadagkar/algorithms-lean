/-
  Theorem 51: Counting Sort & Radix Sort — Stability & Multi-Digit Correctness
  (Harold H. Seward, 1954; Donald E. Knuth, TAOCP Vol. 3)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.CountingRadixSort

/-- Lexicographic non-strict ordering on two `Nat` keys `(k₂, k₁)`:
    primary key `k₂`, tie-broken by secondary key `k₁`. -/
def lexLe {α : Type} (k₂ k₁ : α → Nat) (a b : α) : Prop :=
  k₂ a < k₂ b ∨ (k₂ a = k₂ b ∧ k₁ a ≤ k₁ b)

/-- Helper for counting sort: concatenates buckets `0, 1, ..., b - 1`
    in order, preserving the original relative order within each bucket. -/
def countingSortAux {α : Type} (k : α → Nat) (xs : List α) : Nat → List α
  | 0 => []
  | b + 1 => countingSortAux k xs b ++ xs.filter (fun x => k x == b)

/-- Stable counting sort on keyed records with keys bounded by `< B`. -/
def countingSort {α : Type} (B : Nat) (k : α → Nat) (xs : List α) : List α :=
  countingSortAux k xs B

/-- Extract the `r`-th base-`B` digit (0-indexed from least significant). -/
def digit (B r x : Nat) : Nat :=
  (x / B ^ r) % B

/-- Run `d` passes of LSD radix sort starting at digit index `r`. -/
def radixSortAux (B : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, xs => xs
  | r, d + 1, xs => radixSortAux B (r + 1) d (countingSort B (digit B r) xs)

/-- Least-Significant-Digit (LSD) radix sort in base `B` for `d` digits. -/
def radixSort (B d : Nat) (xs : List Nat) : List Nat :=
  radixSortAux B 0 d xs

/-! ### Part 1: Counting Sort — Membership, Stability, Sortedness, Permutation -/

private theorem mem_countingSortAux {α : Type} (k : α → Nat) (xs : List α) :
    ∀ B x, x ∈ countingSortAux k xs B → x ∈ xs ∧ k x < B
  | 0, _, h => by simp [countingSortAux] at h
  | b + 1, x, h => by
    simp only [countingSortAux, List.mem_append, List.mem_filter, beq_iff_eq] at h
    rcases h with h | ⟨hx, hk⟩
    · obtain ⟨hmem, hlt⟩ := mem_countingSortAux k xs b x h
      exact ⟨hmem, Nat.lt_succ_of_lt hlt⟩
    · exact ⟨hx, by omega⟩

private theorem filter_filter_eq_nil {α : Type} (p q : α → Bool) (xs : List α)
    (hdisj : ∀ x, p x = true → q x = false) :
    (xs.filter p).filter q = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter]
    cases hp : p a
    · exact ih
    · simp only [List.filter, hdisj a hp]
      exact ih

private theorem filter_filter_same {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter]
    cases hp : p a
    · exact ih
    · simp only [List.filter, hp]
      exact congrArg (a :: ·) ih

private theorem countingSortAux_filter_ge {α : Type} (k : α → Nat) (xs : List α) :
    ∀ B v, B ≤ v → (countingSortAux k xs B).filter (fun x => k x == v) = []
  | 0, _, _ => rfl
  | b + 1, v, hbv => by
    simp only [countingSortAux, List.filter_append]
    rw [countingSortAux_filter_ge k xs b v (by omega)]
    rw [filter_filter_eq_nil]
    · rfl
    · intro x hx
      simp only [beq_iff_eq] at hx
      simp only [beq_eq_false_iff_ne]
      omega

private theorem countingSortAux_filter_lt {α : Type} (k : α → Nat) (xs : List α) :
    ∀ B v, v < B →
      (countingSortAux k xs B).filter (fun x => k x == v) = xs.filter (fun x => k x == v)
  | 0, _, h => by omega
  | b + 1, v, h => by
    simp only [countingSortAux, List.filter_append]
    by_cases hvb : v < b
    · rw [countingSortAux_filter_lt k xs b v hvb]
      rw [filter_filter_eq_nil]
      · simp
      · intro x hx
        simp only [beq_iff_eq] at hx
        simp only [beq_eq_false_iff_ne]
        omega
    · have heq : v = b := by omega
      subst heq
      rw [countingSortAux_filter_ge k xs v v (Nat.le_refl _)]
      rw [filter_filter_same]
      rfl

/-- **Counting Sort Stability:** Filtering the output of `countingSort B k xs`
    for any key `v < B` produces the exact same sublist in the exact same order
    as filtering `xs` for key `v`. -/
theorem countingSort_stable {α : Type} (B : Nat) (k : α → Nat) (xs : List α)
    (v : Nat) (hv : v < B) :
    (countingSort B k xs).filter (fun x => k x == v) = xs.filter (fun x => k x == v) :=
  countingSortAux_filter_lt k xs B v hv

/-- **Counting Sort Sortedness:** `countingSort B k xs` is non-decreasing
    under key `k`. -/
theorem countingSort_sorted {α : Type} (B : Nat) (k : α → Nat) (xs : List α) :
    List.Pairwise (fun a b => k a ≤ k b) (countingSort B k xs) := by
  unfold countingSort
  induction B with
  | zero => exact List.Pairwise.nil
  | succ b ih =>
    simp only [countingSortAux, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · have hconst : ∀ ys : List α,
          List.Pairwise (fun x y => k x ≤ k y) (ys.filter (fun x => k x == b)) := by
        intro ys
        induction ys with
        | nil => exact List.Pairwise.nil
        | cons a tl ihy =>
          simp only [List.filter]
          cases hka : (k a == b)
          · exact ihy
          · refine List.Pairwise.cons ?_ ihy
            intro y hy
            simp only [List.mem_filter, beq_iff_eq] at hy
            simp only [beq_iff_eq] at hka
            omega
      exact hconst xs
    · intro x hx y hy
      have ⟨_, hlt⟩ := mem_countingSortAux k xs b x hx
      simp only [List.mem_filter, beq_iff_eq] at hy
      omega

private theorem filter_disjoint_perm {α : Type} (p q : α → Bool) (xs : List α)
    (hdisj : ∀ x, p x = true → q x = false) :
    List.Perm (xs.filter p ++ xs.filter q) (xs.filter (fun x => p x || q x)) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a tl ih =>
    simp only [List.filter]
    cases hp : p a
    · cases hq : q a
      · simpa using ih
      · simp only [Bool.false_or]
        exact List.Perm.trans List.perm_middle (List.Perm.cons a ih)
    · have hq : q a = false := hdisj a hp
      simp only [hq, Bool.true_or, List.cons_append]
      exact List.Perm.cons a ih

private theorem countingSortAux_perm_filter {α : Type} (k : α → Nat) (xs : List α) :
    ∀ B, List.Perm (countingSortAux k xs B) (xs.filter (fun x => decide (k x < B)))
  | 0 => by
    have : xs.filter (fun x => decide (k x < 0)) = [] := by
      induction xs with
      | nil => rfl
      | cons a tl _ => simp [List.filter]
    rw [this]
    exact List.Perm.nil
  | b + 1 => by
    simp only [countingSortAux]
    have h1 : List.Perm
        (countingSortAux k xs b ++ xs.filter (fun x => k x == b))
        (xs.filter (fun x => decide (k x < b)) ++ xs.filter (fun x => k x == b)) :=
      List.Perm.append_right _ (countingSortAux_perm_filter k xs b)
    have h2 : List.Perm
        (xs.filter (fun x => decide (k x < b)) ++ xs.filter (fun x => k x == b))
        (xs.filter (fun x => decide (k x < b) || (k x == b))) := by
      apply filter_disjoint_perm
      intro x hx
      simp only [decide_eq_true_eq] at hx
      simp only [beq_eq_false_iff_ne]
      omega
    have hpred : (fun x => decide (k x < b) || (k x == b)) = (fun x => decide (k x < b + 1)) := by
      funext x
      by_cases hlt : k x < b
      · have hlt1 : k x < b + 1 := by omega
        simp [hlt, hlt1]
      · by_cases heq : k x = b
        · simp [heq]
        · have hge : ¬ (k x < b + 1) := by omega
          simp [hlt, heq, hge]
    rw [hpred] at h2
    exact List.Perm.trans h1 h2

private theorem filter_eq_self_of_forall {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : p a = true := h a (List.mem_cons_self)
    have htl : ∀ x ∈ tl, p x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter, ha]
    exact congrArg (a :: ·) (ih htl)

/-- **Counting Sort Permutation:** If all keys in `xs` are strictly less than `B`,
    then `countingSort B k xs` is a permutation of `xs`. -/
theorem countingSort_perm {α : Type} (B : Nat) (k : α → Nat) (xs : List α)
    (hbound : ∀ x ∈ xs, k x < B) :
    List.Perm (countingSort B k xs) xs := by
  unfold countingSort
  have h1 := countingSortAux_perm_filter k xs B
  have h2 : xs.filter (fun x => decide (k x < B)) = xs := by
    apply filter_eq_self_of_forall
    intro x hx
    simp [hbound x hx]
  rw [h2] at h1
  exact h1

/-! ### Part 2: Lexicographic Stability Lemma -/

private theorem filter_eq_nil_of_forall {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    have ha : p a = false := h a List.mem_cons_self
    have htl : ∀ x ∈ tl, p x = false := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter, ha]
    exact ih htl

private theorem pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool) :
    ∀ {xs : List α}, List.Pairwise R xs → List.Pairwise R (xs.filter p)
  | [], _ => List.Pairwise.nil
  | a :: tl, List.Pairwise.cons ha htl => by
    simp only [List.filter]
    cases p a
    · exact pairwise_filter p htl
    · refine List.Pairwise.cons ?_ (pairwise_filter p htl)
      intro b hb
      exact ha b (List.mem_filter.mp hb).1

private theorem pairwise_lex_of_bucket_sorted {α : Type} (k₂ k₁ : α → Nat) :
    ∀ ys : List α,
      List.Pairwise (fun a b => k₂ a ≤ k₂ b) ys →
      (∀ v, List.Pairwise (fun a b => k₁ a ≤ k₁ b) (ys.filter (fun x => k₂ x == v))) →
      List.Pairwise (lexLe k₂ k₁) ys
  | [], _, _ => List.Pairwise.nil
  | a :: tl, List.Pairwise.cons ha htl, hbuckets => by
    have hbuckets_tl :
        ∀ v, List.Pairwise (fun x y => k₁ x ≤ k₁ y) (tl.filter (fun x => k₂ x == v)) := by
      intro v
      have hv := hbuckets v
      simp only [List.filter] at hv
      cases hka : (k₂ a == v)
      · simpa [hka] using hv
      · simp only [hka] at hv
        cases hv with
        | cons _ hrest => exact hrest
    refine List.Pairwise.cons ?_ (pairwise_lex_of_bucket_sorted k₂ k₁ tl htl hbuckets_tl)
    intro b hb
    have hle : k₂ a ≤ k₂ b := ha b hb
    by_cases hlt : k₂ a < k₂ b
    · exact Or.inl hlt
    · have heq : k₂ a = k₂ b := by omega
      refine Or.inr ⟨heq, ?_⟩
      have hv := hbuckets (k₂ a)
      simp only [List.filter, beq_self_eq_true] at hv
      cases hv with
      | cons hhead _ =>
        apply hhead b
        simp only [List.mem_filter, beq_iff_eq]
        exact ⟨hb, heq.symm⟩

/-- **Lexicographic Stability Lemma:** If `xs` is sorted by `k₁` and `ys` is a
    stable sort of `xs` by `k₂` (sorted by `k₂`, preserving relative order within
    each `k₂`-bucket), then `ys` is sorted lexicographically by `(k₂, k₁)`. -/
theorem stable_sort_lex {α : Type} (k₂ k₁ : α → Nat) (xs ys : List α)
    (hxs : List.Pairwise (fun a b => k₁ a ≤ k₁ b) xs)
    (hys : List.Pairwise (fun a b => k₂ a ≤ k₂ b) ys)
    (hstable : ∀ v, ys.filter (fun x => k₂ x == v) = xs.filter (fun x => k₂ x == v)) :
    List.Pairwise (lexLe k₂ k₁) ys := by
  apply pairwise_lex_of_bucket_sorted k₂ k₁ ys hys
  intro v
  rw [hstable v]
  exact pairwise_filter (fun x => k₂ x == v) hxs

/-- Corollary for `countingSort`: stably sorting by `k₁` and then by `k₂`
    (with `k₂`-keys `< B₂`) sorts lexicographically by `(k₂, k₁)`. -/
theorem countingSort_compose_lex {α : Type} (B₁ B₂ : Nat) (k₁ k₂ : α → Nat) (xs : List α)
    (hbound₂ : ∀ x ∈ xs, k₂ x < B₂) :
    List.Pairwise (lexLe k₂ k₁) (countingSort B₂ k₂ (countingSort B₁ k₁ xs)) := by
  have hxs1 : List.Pairwise (fun a b => k₁ a ≤ k₁ b) (countingSort B₁ k₁ xs) :=
    countingSort_sorted B₁ k₁ xs
  have hys : List.Pairwise (fun a b => k₂ a ≤ k₂ b) (countingSort B₂ k₂ (countingSort B₁ k₁ xs)) :=
    countingSort_sorted B₂ k₂ _
  apply stable_sort_lex k₂ k₁ (countingSort B₁ k₁ xs) _ hxs1 hys
  intro v
  by_cases hv : v < B₂
  · exact countingSort_stable B₂ k₂ _ v hv
  · rw [countingSort, countingSortAux_filter_ge k₂ _ B₂ v (by omega)]
    symm
    apply filter_eq_nil_of_forall
    intro x hx
    have ⟨hxmem, _⟩ := mem_countingSortAux k₁ xs B₁ x hx
    have hlt := hbound₂ x hxmem
    simp only [beq_eq_false_iff_ne]
    omega

/-! ### Part 3: LSD Radix Sort Correctness -/

private theorem mod_pow_succ (B r x : Nat) (hB : 0 < B) :
    x % B ^ (r + 1) = digit B r x * B ^ r + x % B ^ r := by
  unfold digit
  have hpow_pos : 0 < B ^ r := Nat.pow_pos hB
  have hdiv : x = (x / B ^ r) * B ^ r + x % B ^ r := by
    have := Nat.div_add_mod x (B ^ r)
    rw [Nat.mul_comm] at this
    exact this.symm
  have hq : x / B ^ r = (x / B ^ r / B) * B + (x / B ^ r) % B := by
    have := Nat.div_add_mod (x / B ^ r) B
    rw [Nat.mul_comm] at this
    exact this.symm
  have hdecomp : x = (x / B ^ r / B) * B ^ (r + 1) + ((x / B ^ r) % B * B ^ r + x % B ^ r) := by
    calc x = (x / B ^ r) * B ^ r + x % B ^ r := hdiv
      _ = ((x / B ^ r / B) * B + (x / B ^ r) % B) * B ^ r + x % B ^ r := by rw [← hq]
      _ = (x / B ^ r / B) * (B * B ^ r) + ((x / B ^ r) % B * B ^ r + x % B ^ r) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = (x / B ^ r / B) * B ^ (r + 1) + ((x / B ^ r) % B * B ^ r + x % B ^ r) := by
            rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B]
  have hrem_lt : (x / B ^ r) % B * B ^ r + x % B ^ r < B ^ (r + 1) := by
    have h1 : (x / B ^ r) % B + 1 ≤ B := Nat.mod_lt _ hB
    have h2 : x % B ^ r < B ^ r := Nat.mod_lt _ hpow_pos
    have h3 : ((x / B ^ r) % B + 1) * B ^ r ≤ B * B ^ r := Nat.mul_le_mul_right _ h1
    rw [Nat.pow_succ, Nat.mul_comm (B ^ r) B]
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  calc x % B ^ (r + 1)
      = ((x / B ^ r / B) * B ^ (r + 1) + ((x / B ^ r) % B * B ^ r + x % B ^ r)) % B ^ (r + 1) := by
          rw [← hdecomp]
    _ = (((x / B ^ r) % B * B ^ r + x % B ^ r) + B ^ (r + 1) * (x / B ^ r / B)) % B ^ (r + 1) := by
          rw [Nat.add_comm, Nat.mul_comm (x / B ^ r / B) (B ^ (r + 1))]
    _ = ((x / B ^ r) % B * B ^ r + x % B ^ r) % B ^ (r + 1) := by
          rw [Nat.add_mul_mod_self_left]
    _ = (x / B ^ r) % B * B ^ r + x % B ^ r := Nat.mod_eq_of_lt hrem_lt

private theorem lexLe_digit_implies_mod_le (B r a b : Nat) (hB : 0 < B)
    (hlex : lexLe (digit B r) (fun x => x % B ^ r) a b) :
    a % B ^ (r + 1) ≤ b % B ^ (r + 1) := by
  rw [mod_pow_succ B r a hB, mod_pow_succ B r b hB]
  have hpow_pos : 0 < B ^ r := Nat.pow_pos hB
  rcases hlex with hlt | ⟨heq, hle⟩
  · have h1 : digit B r a + 1 ≤ digit B r b := hlt
    have h2 : (digit B r a + 1) * B ^ r ≤ digit B r b * B ^ r := Nat.mul_le_mul_right _ h1
    have h3 : a % B ^ r < B ^ r := Nat.mod_lt _ hpow_pos
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h4 : digit B r a * B ^ r + a % B ^ r < digit B r b * B ^ r :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left h3 _) h2
    exact Nat.le_trans (Nat.le_of_lt h4) (Nat.le_add_right _ _)
  · dsimp only at hle
    rw [heq]
    omega

private theorem radixSortAux_perm (B : Nat) (hB : 0 < B) :
    ∀ r d xs, List.Perm (radixSortAux B r d xs) xs
  | _, 0, _ => List.Perm.refl _
  | r, d + 1, xs => by
    simp only [radixSortAux]
    have hstep : List.Perm (countingSort B (digit B r) xs) xs := by
      apply countingSort_perm
      intro x _
      exact Nat.mod_lt _ hB
    exact List.Perm.trans (radixSortAux_perm B hB (r + 1) d _) hstep

private theorem radixSortAux_sorted_mod (B : Nat) (hB : 0 < B) :
    ∀ d r xs,
      List.Pairwise (fun a b => a % B ^ r ≤ b % B ^ r) xs →
      List.Pairwise (fun a b => a % B ^ (r + d) ≤ b % B ^ (r + d)) (radixSortAux B r d xs)
  | 0, r, xs, hsorted => by simpa [radixSortAux] using hsorted
  | d + 1, r, xs, hsorted => by
    simp only [radixSortAux]
    have hys : List.Pairwise (fun a b => digit B r a ≤ digit B r b)
        (countingSort B (digit B r) xs) :=
      countingSort_sorted B (digit B r) xs
    have hstable : ∀ v, (countingSort B (digit B r) xs).filter (fun x => digit B r x == v) =
        xs.filter (fun x => digit B r x == v) := by
      intro v
      by_cases hv : v < B
      · exact countingSort_stable B (digit B r) xs v hv
      · rw [countingSort, countingSortAux_filter_ge (digit B r) xs B v (by omega)]
        symm
        apply filter_eq_nil_of_forall
        intro x _
        have hlt : digit B r x < B := Nat.mod_lt _ hB
        simp only [beq_eq_false_iff_ne]
        omega
    have hlex : List.Pairwise (lexLe (digit B r) (fun x => x % B ^ r))
        (countingSort B (digit B r) xs) :=
      stable_sort_lex (digit B r) (fun x => x % B ^ r) xs _ hsorted hys hstable
    have hnext : List.Pairwise (fun a b => a % B ^ (r + 1) ≤ b % B ^ (r + 1))
        (countingSort B (digit B r) xs) :=
      List.Pairwise.imp (fun h => lexLe_digit_implies_mod_le B r _ _ hB h) hlex
    have hrec := radixSortAux_sorted_mod B hB d (r + 1) _ hnext
    have heq : r + 1 + d = r + (d + 1) := by omega
    rw [heq] at hrec
    exact hrec

private theorem pairwise_mod_one (B : Nat) :
    ∀ xs : List Nat, List.Pairwise (fun a b => a % B ^ 0 ≤ b % B ^ 0) xs
  | [] => List.Pairwise.nil
  | _ :: tl => List.Pairwise.cons (fun _ _ => by simp [Nat.pow_zero, Nat.mod_one]) (pairwise_mod_one B tl)

/-- **LSD Radix Sort Permutation:** For any base `B ≥ 2` and digit count `d`,
    `radixSort B d xs` is a permutation of `xs`. -/
theorem radixSort_perm (B d : Nat) (hB : 2 ≤ B) (xs : List Nat) :
    List.Perm (radixSort B d xs) xs :=
  radixSortAux_perm B (by omega) 0 d xs

/-- **LSD Radix Sort Sortedness:** For any base `B ≥ 2`, digit count `d`, and
    input list `xs` whose elements are all `< B ^ d`, `radixSort B d xs` is
    sorted in non-decreasing order (`≤`). -/
theorem radixSort_sorted (B d : Nat) (hB : 2 ≤ B) (xs : List Nat)
    (hbound : ∀ x ∈ xs, x < B ^ d) :
    List.Pairwise (· ≤ ·) (radixSort B d xs) := by
  unfold radixSort
  have hbase : List.Pairwise (fun a b => a % B ^ 0 ≤ b % B ^ 0) xs := pairwise_mod_one B xs
  have hmod := radixSortAux_sorted_mod B (by omega) d 0 xs hbase
  simp only [Nat.zero_add] at hmod
  have hperm := radixSortAux_perm B (by omega) 0 d xs
  have hbound_out : ∀ x ∈ radixSortAux B 0 d xs, x < B ^ d :=
    fun x hx => hbound x (hperm.subset hx)
  have hconv : ∀ ys : List Nat,
      (∀ x ∈ ys, x < B ^ d) →
      List.Pairwise (fun a b => a % B ^ d ≤ b % B ^ d) ys →
      List.Pairwise (· ≤ ·) ys := by
    intro ys
    induction ys with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons a tl ih =>
      intro hb hp
      cases hp with
      | cons ha htl =>
        refine List.Pairwise.cons ?_ (ih (fun x hx => hb x (List.mem_cons_of_mem a hx)) htl)
        intro b hbm
        have hab := ha b hbm
        rw [Nat.mod_eq_of_lt (hb a List.mem_cons_self),
            Nat.mod_eq_of_lt (hb b (List.mem_cons_of_mem a hbm))] at hab
        exact hab
  exact hconv _ hbound_out hmod

end Algorithms.CountingRadixSort

#print axioms Algorithms.CountingRadixSort.countingSort_stable
#print axioms Algorithms.CountingRadixSort.countingSort_sorted
#print axioms Algorithms.CountingRadixSort.countingSort_perm
#print axioms Algorithms.CountingRadixSort.stable_sort_lex
#print axioms Algorithms.CountingRadixSort.countingSort_compose_lex
#print axioms Algorithms.CountingRadixSort.radixSort_perm
#print axioms Algorithms.CountingRadixSort.radixSort_sorted
