namespace Algorithms.KthTwoSortedArrays

/-!
# Binary Search for the $k$-th Element & Median of Two Sorted Arrays

Formalization of the classic halving / binary-search selection algorithm for
finding the $k$-th smallest element (0-indexed) and lower median of the union
of two sorted arrays (Shamos 1975; Cormen–Leiserson–Rivest–Stein, CLRS).

Given sorted lists `A, B : List Nat` and index `k : Nat`, at each step with
`k > 0` and both lists nonempty, we probe at offsets
`i = min ((k + 1) / 2) A.length` and `j = min ((k + 1) / 2) B.length`,
compare `A[i - 1]` with `B[j - 1]`, and discard the prefix of length `i` from
`A` or `j` from `B`.

We prove:
1. `kthTwoSorted k A B = (merge A B)[k]?` for all sorted `A, B` (in particular
   for all `k < A.length + B.length`), and the corresponding median theorem.
2. `kthSteps k A B ≤ 2 * log2 (k + 1) + 2` for all `k, A, B`.
-/

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | singleton (x : Nat) : Sorted [x]
  | cons {x y : Nat} {xs : List Nat} (hxy : x ≤ y) (h : Sorted (y :: xs)) :
      Sorted (x :: y :: xs)

def Perm (xs ys : List Nat) : Prop :=
  ∀ v : Nat, xs.count v = ys.count v

/-! ## Basic Sortedness, Permutation, and Merge Lemmas -/

theorem sorted_tail {x : Nat} {xs : List Nat} (h : Sorted (x :: xs)) : Sorted xs := by
  cases h with
  | singleton => exact Sorted.nil
  | cons _ htail => exact htail

theorem sorted_head_le_mem {x : Nat} {xs : List Nat} (h : Sorted (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
      cases h with
      | cons hxz htail =>
          intro y hy
          cases hy with
          | head => exact hxz
          | tail _ hmem => exact Nat.le_trans hxz (ih htail y hmem)

theorem sorted_append_of_le {xs ys : List Nat}
    (hx : Sorted xs) (hy : Sorted ys) (hle : ∀ a ∈ xs, ∀ b ∈ ys, a ≤ b) :
    Sorted (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => exact Sorted.singleton x
          | cons y ys =>
              exact Sorted.cons (hle x List.mem_cons_self y List.mem_cons_self) hy
      | cons x' xs' =>
          cases hx with
          | cons hxx' htail =>
              have hrec : Sorted ((x' :: xs') ++ ys) :=
                ih htail (fun a ha b hb => hle a (List.mem_cons_of_mem x ha) b hb)
              exact Sorted.cons hxx' hrec

theorem sorted_filter {xs : List Nat} (p : Nat → Bool) (h : Sorted xs) :
    Sorted (xs.filter p) := by
  induction xs with
  | nil => exact Sorted.nil
  | cons x xs ih =>
      have htail := ih (sorted_tail h)
      simp only [List.filter_cons]
      cases hp : p x with
      | false => exact htail
      | true =>
          cases hfilt : xs.filter p with
          | nil => exact Sorted.singleton x
          | cons y ys =>
              rw [hfilt] at htail
              have hy_mem : y ∈ xs := by
                have : y ∈ xs.filter p := by rw [hfilt]; exact List.mem_cons_self
                exact (List.mem_filter.mp this).1
              exact Sorted.cons (sorted_head_le_mem h y hy_mem) htail

theorem sorted_take {xs : List Nat} (n : Nat) (h : Sorted xs) : Sorted (xs.take n) := by
  induction xs generalizing n with
  | nil => simp; exact Sorted.nil
  | cons x xs ih =>
      cases n with
      | zero => exact Sorted.nil
      | succ n =>
          simp only [List.take_succ_cons]
          cases xs with
          | nil => simp; exact Sorted.singleton x
          | cons y ys =>
              cases n with
              | zero => exact Sorted.singleton x
              | succ n' =>
                  cases h with
                  | cons hxy htail =>
                      exact Sorted.cons hxy (ih (n' + 1) htail)

theorem sorted_drop {xs : List Nat} (n : Nat) (h : Sorted xs) : Sorted (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp; exact Sorted.nil
  | cons x xs ih =>
      cases n with
      | zero => exact h
      | succ n =>
          simp only [List.drop_succ_cons]
          exact ih n (sorted_tail h)

theorem mem_of_count_pos {xs : List Nat} {v : Nat} (h : 0 < xs.count v) : v ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.count_cons] at h
      by_cases hvx : x = v
      · subst hvx; exact List.mem_cons_self
      · have hbeq : (x == v) = false := beq_false_of_ne hvx
        rw [hbeq] at h
        exact List.mem_cons_of_mem x (ih (by simpa using h))

theorem sorted_perm_eq {xs ys : List Nat}
    (hx : Sorted xs) (hy : Sorted ys) (hp : Perm xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hc := hp y
          simp at hc
  | cons x xs ih =>
      cases ys with
      | nil =>
          have hc := hp x
          simp at hc
      | cons y ys =>
          have hx_in_y : x ∈ y :: ys := by
            apply mem_of_count_pos
            rw [← hp x]
            simp
          have hy_in_x : y ∈ x :: xs := by
            apply mem_of_count_pos
            rw [hp y]
            simp
          have hxy : x ≤ y := by
            cases hy_in_x with
            | head => exact Nat.le_refl _
            | tail _ hmem => exact sorted_head_le_mem hx y hmem
          have hyx : y ≤ x := by
            cases hx_in_y with
            | head => exact Nat.le_refl _
            | tail _ hmem => exact sorted_head_le_mem hy x hmem
          have heq : x = y := Nat.le_antisymm hxy hyx
          subst heq
          congr 1
          apply ih (sorted_tail hx) (sorted_tail hy)
          intro v
          have hc := hp v
          simp only [List.count_cons] at hc
          omega

theorem sorted_getElem_le {xs : List Nat} (h : Sorted xs) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j] := by
  induction xs with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact Nat.le_refl _
          | succ j =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hj' : j < xs.length := by simp at hj; omega
              exact sorted_head_le_mem h (xs[j]'hj') (List.getElem_mem hj')
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              simp only [List.getElem_cons_succ]
              exact ih (sorted_tail h) i j (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem mem_take_le_last {xs : List Nat} (h : Sorted xs) {i : Nat}
    (hi1 : 1 ≤ i) (hi2 : i ≤ xs.length) :
    ∀ a ∈ xs.take i, a ≤ xs[i - 1]'(by omega) := by
  intro a ha
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem ha
  have hk_i : k < i := by
    rw [List.length_take] at hk_lt
    omega
  have hk_len : k < xs.length := by omega
  have ha_eq : a = xs[k]'hk_len := by
    rw [← hk_eq, List.getElem_take]
  rw [ha_eq]
  exact sorted_getElem_le h k (i - 1) hk_len (by omega) (by omega)

theorem last_le_mem_drop {xs : List Nat} (h : Sorted xs) {i : Nat}
    (hi1 : 1 ≤ i) (hi2 : i ≤ xs.length) :
    ∀ a ∈ xs.drop i, xs[i - 1]'(by omega) ≤ a := by
  intro a ha
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem ha
  have hk_len : i + k < xs.length := by
    rw [List.length_drop] at hk_lt
    omega
  have ha_eq : a = xs[i + k]'hk_len := by
    rw [← hk_eq, List.getElem_drop]
  rw [ha_eq]
  exact sorted_getElem_le h (i - 1) (i + k) (by omega) hk_len (by omega)

theorem last_le_mem_drop_pred {xs : List Nat} (h : Sorted xs) {j : Nat}
    (hj1 : 1 ≤ j) (hj2 : j ≤ xs.length) :
    ∀ b ∈ xs.drop (j - 1), xs[j - 1]'(by omega) ≤ b := by
  intro b hb
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hb
  have hk_len : j - 1 + k < xs.length := by
    rw [List.length_drop] at hk_lt
    omega
  have hb_eq : b = xs[j - 1 + k]'hk_len := by
    rw [← hk_eq, List.getElem_drop]
  rw [hb_eq]
  exact sorted_getElem_le h (j - 1) (j - 1 + k) (by omega) hk_len (by omega)

/-! ## Merge Specification -/

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if x ≤ y then
        x :: merge xs (y :: ys)
      else
        y :: merge (x :: xs) ys

theorem merge_nil_left (ys : List Nat) : merge [] ys = ys := by simp [merge]

theorem merge_nil_right (xs : List Nat) : merge xs [] = xs := by
  cases xs <;> simp [merge]

theorem merge_count (xs ys : List Nat) (v : Nat) :
    (merge xs ys).count v = xs.count v + ys.count v := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · simp only [List.count_cons, ihx (y :: ys)]
            omega
          · simp only [List.count_cons, ihy]
            omega

theorem merge_length (xs ys : List Nat) :
    (merge xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · simp only [List.length_cons, ihx (y :: ys)]
            omega
          · simp only [List.length_cons, ihy]
            omega

theorem merge_mem {xs ys : List Nat} {v : Nat} :
    v ∈ merge xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · simp only [List.mem_cons, ihx]
            constructor
            · rintro (rfl | h | h)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            · rintro ((rfl | h) | h)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
          · simp only [List.mem_cons, ihy]
            constructor
            · rintro (rfl | h | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | (rfl | h))
              · exact Or.inr (Or.inl h)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h)

theorem merge_sorted {xs ys : List Nat} (hx : Sorted xs) (hy : Sorted ys) :
    Sorted (merge xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [merge] using hy
  | cons x xs ihx =>
      induction ys with
      | nil => simpa [merge] using hx
      | cons y ys ihy =>
          simp only [merge]
          split
          · next hxy =>
              have hrec := ihx (sorted_tail hx) hy
              cases hm : merge xs (y :: ys) with
              | nil => exact Sorted.singleton x
              | cons z zs =>
                  rw [hm] at hrec
                  have hz : z ∈ xs ∨ z ∈ y :: ys := by
                    apply merge_mem.mp
                    rw [hm]; exact List.mem_cons_self
                  have hxz : x ≤ z := by
                    cases hz with
                    | inl hzx => exact sorted_head_le_mem hx z hzx
                    | inr hzy =>
                        cases hzy with
                        | head => exact hxy
                        | tail _ hmem => exact Nat.le_trans hxy (sorted_head_le_mem hy z hmem)
                  exact Sorted.cons hxz hrec
          · next hxy =>
              have hyx : y ≤ x := by omega
              have hrec := ihy (sorted_tail hy)
              cases hm : merge (x :: xs) ys with
              | nil => exact Sorted.singleton y
              | cons z zs =>
                  rw [hm] at hrec
                  have hz : z ∈ x :: xs ∨ z ∈ ys := by
                    apply merge_mem.mp
                    rw [hm]; exact List.mem_cons_self
                  have hyz : y ≤ z := by
                    cases hz with
                    | inl hzx =>
                        cases hzx with
                        | head => exact hyx
                        | tail _ hmem => exact Nat.le_trans hyx (sorted_head_le_mem hx z hmem)
                    | inr hzy => exact sorted_head_le_mem hy z hzy
                  exact Sorted.cons hyz hrec

theorem merge_comm {xs ys : List Nat} (hx : Sorted xs) (hy : Sorted ys) :
    merge xs ys = merge ys xs := by
  apply sorted_perm_eq (merge_sorted hx hy) (merge_sorted hy hx)
  intro v
  rw [merge_count, merge_count]
  omega

theorem count_filter (xs : List Nat) (p : Nat → Bool) (v : Nat) :
    (xs.filter p).count v = if p v then xs.count v else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hxv : x = v
      · subst hxv
        cases hp : p x <;> simp [ih, hp]
      · have hbeq : (x == v) = false := beq_false_of_ne hxv
        cases hp : p x <;> simp [List.count_cons, hbeq, ih]

theorem sorted_split_lt_ge {xs : List Nat} (h : Sorted xs) (x : Nat) :
    xs = xs.filter (fun v => decide (v < x)) ++ xs.filter (fun v => decide (x ≤ v)) := by
  apply sorted_perm_eq h
  · apply sorted_append_of_le (sorted_filter _ h) (sorted_filter _ h)
    intro a ha b hb
    have ha' : a < x := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : x ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
    omega
  · intro v
    rw [List.count_append, count_filter, count_filter]
    by_cases hv : v < x
    · have hge : ¬(x ≤ v) := by omega
      simp [hv, hge]
    · have hge : x ≤ v := by omega
      simp [hv, hge]

theorem filter_merge_length (xs ys : List Nat) (p : Nat → Bool) :
    ((merge xs ys).filter p).length = (xs.filter p).length + (ys.filter p).length := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [merge]
      | cons y ys ihy =>
          simp only [merge]
          split
          · cases hp : p x <;> simp [List.filter_cons, hp, ihx (y :: ys)] <;> omega
          · cases hp : p y <;> simp [List.filter_cons, hp, ihy] <;> omega

theorem filter_eq_nil_of_forall_false {xs : List Nat} {p : Nat → Bool}
    (h : ∀ a ∈ xs, p a = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, h x List.mem_cons_self]
      exact ih (fun a ha => h a (List.mem_cons_of_mem x ha))

/-! ## Key Prefix-Elimination Lemma -/

theorem merge_drop_left_getElem? {A B : List Nat} {k i j : Nat}
    (hA : Sorted A) (hB : Sorted B)
    (hi1 : 1 ≤ i) (hi2 : i ≤ A.length)
    (hj1 : 1 ≤ j) (hj2 : j ≤ B.length)
    (hij : i + j ≤ k + 1)
    (hcmp : A[i - 1]'(by omega) ≤ B[j - 1]'(by omega)) :
    (merge (A.drop i) B)[k - i]? = (merge A B)[k]? := by
  let x := A[i - 1]'(by omega)
  let A1 := A.take i
  let A2 := A.drop i
  let M := merge A2 B
  let plt : Nat → Bool := fun v => decide (v < x)
  let pge : Nat → Bool := fun v => decide (x ≤ v)
  let M_lt := M.filter plt
  let M_ge := M.filter pge
  have hA1 : Sorted A1 := sorted_take i hA
  have hA2 : Sorted A2 := sorted_drop i hA
  have hM : Sorted M := merge_sorted hA2 hB
  have hM_split : M = M_lt ++ M_ge := sorted_split_lt_ge hM x
  have hAB_eq : merge A B = (merge A1 M_lt) ++ M_ge := by
    apply sorted_perm_eq (merge_sorted hA hB)
    · apply sorted_append_of_le (merge_sorted hA1 (sorted_filter plt hM)) (sorted_filter pge hM)
      intro a ha b hb
      have hb_ge : x ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
      have ha_le : a ≤ x := by
        cases merge_mem.mp ha with
        | inl ha1 => exact mem_take_le_last hA hi1 hi2 a ha1
        | inr ham =>
            have hlt : a < x := of_decide_eq_true (List.mem_filter.mp ham).2
            omega
      exact Nat.le_trans ha_le hb_ge
    · intro v
      rw [merge_count, List.count_append, merge_count, count_filter, count_filter]
      have hA_split : A.count v = A1.count v + A2.count v := by
        conv => lhs; rw [← List.take_append_drop i A]
        rw [List.count_append]
      have hM_cnt : M.count v = A2.count v + B.count v := merge_count A2 B v
      by_cases hv : v < x
      · have hge : ¬(x ≤ v) := by omega
        simp [plt, pge, hv, hge, hA_split, hM_cnt]; omega
      · have hge : x ≤ v := by omega
        simp [plt, pge, hv, hge, hA_split, hM_cnt]; omega
  have hA2_lt_nil : A2.filter plt = [] := by
    apply filter_eq_nil_of_forall_false
    intro a ha
    have hxa : x ≤ a := last_le_mem_drop hA hi1 hi2 a ha
    exact decide_eq_false (by omega)
  have hBdrop_lt_nil : (B.drop (j - 1)).filter plt = [] := by
    apply filter_eq_nil_of_forall_false
    intro b hb
    have hyb : B[j - 1]'(by omega) ≤ b := last_le_mem_drop_pred hB hj1 hj2 b hb
    have hxb : x ≤ b := Nat.le_trans hcmp hyb
    exact decide_eq_false (by omega)
  have hB_lt_len : (B.filter plt).length ≤ j - 1 := by
    have hB_eq : B = B.take (j - 1) ++ B.drop (j - 1) := (List.take_append_drop (j - 1) B).symm
    conv => lhs; rw [hB_eq]
    rw [List.filter_append, hBdrop_lt_nil, List.append_nil]
    have h1 := List.length_filter_le plt (B.take (j - 1))
    rw [List.length_take] at h1
    omega
  have hMlt_len : M_lt.length ≤ j - 1 := by
    have hlen : M_lt.length = (A2.filter plt).length + (B.filter plt).length :=
      filter_merge_length A2 B plt
    rw [hA2_lt_nil] at hlen
    simp at hlen
    omega
  have hA1_len : A1.length = i := by
    simp [A1, List.length_take]; omega
  have hleft_len : (merge A1 M_lt).length = i + M_lt.length := by
    rw [merge_length, hA1_len]
  have hk_ge1 : (merge A1 M_lt).length ≤ k := by omega
  have hk_ge2 : M_lt.length ≤ k - i := by omega
  rw [hAB_eq]
  change M[k - i]? = ((merge A1 M_lt) ++ M_ge)[k]?
  rw [hM_split]
  rw [List.getElem?_append_right hk_ge1]
  rw [List.getElem?_append_right hk_ge2]
  rw [hleft_len]
  have hidx : k - i - M_lt.length = k - (i + M_lt.length) := by omega
  rw [hidx]

/-! ## Halving $k$-th Element Algorithm & Step Counter -/

def kthTwoSorted (k : Nat) (A B : List Nat) : Option Nat :=
  match A, B with
  | [], _ => B[k]?
  | _, [] => A[k]?
  | a :: as, b :: bs =>
      if hk : k = 0 then
        some (min a b)
      else
        let step := (k + 1) / 2
        let i := min step (a :: as).length
        let j := min step (b :: bs).length
        have hi : i - 1 < (a :: as).length := by simp [i, step]; omega
        have hj : j - 1 < (b :: bs).length := by simp [j, step]; omega
        if (a :: as)[i - 1]'hi ≤ (b :: bs)[j - 1]'hj then
          kthTwoSorted (k - i) ((a :: as).drop i) (b :: bs)
        else
          kthTwoSorted (k - j) (a :: as) ((b :: bs).drop j)
termination_by k + A.length + B.length
decreasing_by
  · have : 1 ≤ i := by simp [i, step]; omega
    simp only [List.length_drop, List.length_cons] at *
    omega
  · have : 1 ≤ j := by simp [j, step]; omega
    simp only [List.length_drop, List.length_cons] at *
    omega

def kthSteps (k : Nat) (A B : List Nat) : Nat :=
  match A, B with
  | [], _ => 1
  | _, [] => 1
  | a :: as, b :: bs =>
      if hk : k = 0 then
        1
      else
        let step := (k + 1) / 2
        let i := min step (a :: as).length
        let j := min step (b :: bs).length
        have hi : i - 1 < (a :: as).length := by simp [i, step]; omega
        have hj : j - 1 < (b :: bs).length := by simp [j, step]; omega
        if (a :: as)[i - 1]'hi ≤ (b :: bs)[j - 1]'hj then
          1 + kthSteps (k - i) ((a :: as).drop i) (b :: bs)
        else
          1 + kthSteps (k - j) (a :: as) ((b :: bs).drop j)
termination_by k + A.length + B.length
decreasing_by
  · have : 1 ≤ i := by simp [i, step]; omega
    simp only [List.length_drop, List.length_cons] at *
    omega
  · have : 1 ≤ j := by simp [j, step]; omega
    simp only [List.length_drop, List.length_cons] at *
    omega

def medianTwoSorted (A B : List Nat) : Option Nat :=
  kthTwoSorted ((A.length + B.length - 1) / 2) A B

/-! ## Correctness of `kthTwoSorted` and `medianTwoSorted` -/

theorem kthTwoSorted_correct_all (k : Nat) (A B : List Nat)
    (hA : Sorted A) (hB : Sorted B) :
    kthTwoSorted k A B = (merge A B)[k]? := by
  match A, B with
  | [], B => unfold kthTwoSorted; simp [merge]
  | a :: as, [] => unfold kthTwoSorted; simp [merge]
  | a :: as, b :: bs =>
      unfold kthTwoSorted
      by_cases hk : k = 0
      · subst hk
        simp only [merge]
        by_cases hab : a ≤ b
        · simp [hab, Nat.min_eq_left hab]
        · have hba : b ≤ a := by omega
          simp [hab, Nat.min_eq_right hba]
      · simp only [dite_eq_right_of_eq_false (eq_false hk)]
        let step := (k + 1) / 2
        let i := min step (a :: as).length
        let j := min step (b :: bs).length
        have hi1 : 1 ≤ i := by simp [i, step]; omega
        have hi2 : i ≤ (a :: as).length := Nat.min_le_right _ _
        have hj1 : 1 ≤ j := by simp [j, step]; omega
        have hj2 : j ≤ (b :: bs).length := Nat.min_le_right _ _
        have hij : i + j ≤ k + 1 := by simp [i, j, step]; omega
        split
        · next hcmp =>
            have ih := kthTwoSorted_correct_all (k - i) ((a :: as).drop i) (b :: bs)
              (sorted_drop i hA) hB
            rw [ih]
            exact merge_drop_left_getElem? hA hB hi1 hi2 hj1 hj2 hij hcmp
        · next hcmp =>
            have hcmp' : (b :: bs)[j - 1]'(by omega) ≤ (a :: as)[i - 1]'(by omega) :=
              Nat.le_of_not_le hcmp
            have ih := kthTwoSorted_correct_all (k - j) (a :: as) ((b :: bs).drop j)
              hA (sorted_drop j hB)
            rw [ih]
            rw [merge_comm hA (sorted_drop j hB), merge_comm hA hB]
            exact merge_drop_left_getElem? hB hA hj1 hj2 hi1 hi2 (by omega) hcmp'
termination_by k + A.length + B.length
decreasing_by
  · simp only [List.length_drop, List.length_cons] at *
    omega
  · simp only [List.length_drop, List.length_cons] at *
    omega

theorem kthTwoSorted_correct (k : Nat) (A B : List Nat)
    (hA : Sorted A) (hB : Sorted B) (_hk : k < A.length + B.length) :
    kthTwoSorted k A B = (merge A B)[k]? :=
  kthTwoSorted_correct_all k A B hA hB

theorem medianTwoSorted_correct (A B : List Nat)
    (hA : Sorted A) (hB : Sorted B) (hne : 0 < A.length + B.length) :
    medianTwoSorted A B = (merge A B)[(A.length + B.length - 1) / 2]? :=
  kthTwoSorted_correct ((A.length + B.length - 1) / 2) A B hA hB (by omega)

/-! ## Logarithmic Step Complexity Bound -/

def log2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + log2 (n / 2)
termination_by n

theorem log2_le_of_le {a b : Nat} (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  by_cases ha : a ≤ 1
  · simp [ha]
  · have hb : ¬(b ≤ 1) := by omega
    simp only [ha, hb, ↓reduceIte]
    have ih := log2_le_of_le (a := a / 2) (b := b / 2) (by omega)
    omega
termination_by a

theorem log2_unfold {n : Nat} (hn : 2 ≤ n) : log2 n = 1 + log2 (n / 2) := by
  conv => lhs; unfold log2
  have h : ¬(n ≤ 1) := by omega
  simp [h]

theorem kthSteps_nil_left (k : Nat) (B : List Nat) : kthSteps k [] B = 1 := by
  unfold kthSteps; rfl

theorem kthSteps_nil_right (k : Nat) (A : List Nat) : kthSteps k A [] = 1 := by
  unfold kthSteps; cases A <;> rfl

theorem kthSteps_zero (A B : List Nat) : kthSteps 0 A B = 1 := by
  unfold kthSteps
  cases A with
  | nil => rfl
  | cons a as =>
      cases B with
      | nil => rfl
      | cons b bs => simp

/-- One step from `k ≥ 1` either terminates in ≤ 2 total steps or reduces `k` to
    `k' = k - (k + 1) / 2` with `kthSteps k A B = 1 + kthSteps k' A' B'`. -/
theorem kthSteps_one_step (k : Nat) (A B : List Nat) (hk : 1 ≤ k) :
    kthSteps k A B ≤ 2 ∨
    ∃ A' B', kthSteps k A B = 1 + kthSteps (k - (k + 1) / 2) A' B' := by
  cases A with
  | nil => left; rw [kthSteps_nil_left]; omega
  | cons a as =>
      cases B with
      | nil => left; rw [kthSteps_nil_right]; omega
      | cons b bs =>
          have hkne : k ≠ 0 := by omega
          have hunfold :
              kthSteps k (a :: as) (b :: bs) =
                let step := (k + 1) / 2
                let i := min step (a :: as).length
                let j := min step (b :: bs).length
                if (a :: as)[i - 1]'(by simp [i, step]; omega) ≤
                   (b :: bs)[j - 1]'(by simp [j, step]; omega) then
                  1 + kthSteps (k - i) ((a :: as).drop i) (b :: bs)
                else
                  1 + kthSteps (k - j) (a :: as) ((b :: bs).drop j) := by
            conv => lhs; unfold kthSteps
            simp only [dite_eq_right_of_eq_false (eq_false hkne)]
          rw [hunfold]
          dsimp only
          let step := (k + 1) / 2
          let i := min step (a :: as).length
          let j := min step (b :: bs).length
          split
          · by_cases hle : step ≤ (a :: as).length
            · right
              have hi : i = step := Nat.min_eq_left hle
              refine ⟨(a :: as).drop i, b :: bs, ?_⟩
              change 1 + kthSteps (k - i) ((a :: as).drop i) (b :: bs) =
                     1 + kthSteps (k - step) ((a :: as).drop i) (b :: bs)
              rw [hi]
            · left
              have hi : i = (a :: as).length := Nat.min_eq_right (by omega)
              have hdrop : (a :: as).drop i = [] := by
                rw [hi, List.drop_length]
              change 1 + kthSteps (k - i) ((a :: as).drop i) (b :: bs) ≤ 2
              rw [hdrop, kthSteps_nil_left]
              omega
          · by_cases hle : step ≤ (b :: bs).length
            · right
              have hj : j = step := Nat.min_eq_left hle
              refine ⟨a :: as, (b :: bs).drop j, ?_⟩
              change 1 + kthSteps (k - j) (a :: as) ((b :: bs).drop j) =
                     1 + kthSteps (k - step) (a :: as) ((b :: bs).drop j)
              rw [hj]
            · left
              have hj : j = (b :: bs).length := Nat.min_eq_right (by omega)
              have hdrop : (b :: bs).drop j = [] := by
                rw [hj, List.drop_length]
              change 1 + kthSteps (k - j) (a :: as) ((b :: bs).drop j) ≤ 2
              rw [hdrop, kthSteps_nil_right]
              omega

theorem kthSteps_le_log2 (k : Nat) (A B : List Nat) :
    kthSteps k A B ≤ 2 * log2 (k + 1) + 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [kthSteps_zero]
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      rcases kthSteps_one_step 1 A B (by omega) with hle | ⟨A', B', heq⟩
      · omega
      · rw [heq]
        have h0 : 1 - (1 + 1) / 2 = 0 := by omega
        rw [h0, kthSteps_zero]
        omega
    · rcases kthSteps_one_step k A B (by omega) with hle | ⟨A1, B1, heq1⟩
      · omega
      · have hk1_pos : 1 ≤ k - (k + 1) / 2 := by omega
        rcases kthSteps_one_step (k - (k + 1) / 2) A1 B1 hk1_pos with hle1 | ⟨A2, B2, heq2⟩
        · have hlog : 1 ≤ log2 (k + 1) := by
            rw [log2_unfold (by omega)]
            omega
          rw [heq1]
          omega
        · have hk2_lt : (k - (k + 1) / 2) - ((k - (k + 1) / 2) + 1) / 2 < k := by omega
          have hk2_half :
              ((k - (k + 1) / 2) - ((k - (k + 1) / 2) + 1) / 2) + 1 ≤ (k + 1) / 2 := by omega
          have ih := kthSteps_le_log2
            ((k - (k + 1) / 2) - ((k - (k + 1) / 2) + 1) / 2) A2 B2
          have hlog_mono :
              log2 (((k - (k + 1) / 2) - ((k - (k + 1) / 2) + 1) / 2) + 1) ≤
              log2 ((k + 1) / 2) := log2_le_of_le hk2_half
          have hlog_unfold : log2 (k + 1) = 1 + log2 ((k + 1) / 2) := log2_unfold (by omega)
          rw [heq1, heq2]
          omega
termination_by k

end Algorithms.KthTwoSortedArrays

#print axioms Algorithms.KthTwoSortedArrays.merge_drop_left_getElem?
#print axioms Algorithms.KthTwoSortedArrays.kthTwoSorted_correct
#print axioms Algorithms.KthTwoSortedArrays.medianTwoSorted_correct
#print axioms Algorithms.KthTwoSortedArrays.kthSteps_le_log2
