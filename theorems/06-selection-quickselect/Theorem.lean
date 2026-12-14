/-
  Order Statistics & Quickselect Correctness (Hoare 1961)
  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.SelectionQuickselect

/-- A list of natural numbers is sorted in non-decreasing order. -/
inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | single (a : Nat) : Sorted [a]
  | cons {a b : Nat} {xs : List Nat} : a ≤ b → Sorted (b :: xs) → Sorted (a :: b :: xs)

/-- Insert a natural number into a sorted list. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

/-- Insertion sort on `List Nat`. -/
def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

/-- Hoare's Quickselect (3-way Dutch National Flag partition):
    returns the `k`-th smallest element (0-indexed) of `xs`, or `none` if `k ≥ xs.length`. -/
def quickselect (k : Nat) : List Nat → Option Nat
  | [] => none
  | p :: rest =>
    let lt := rest.filter (· < p)
    let eq := p :: rest.filter (· == p)
    let gt := rest.filter (· > p)
    if k < lt.length then
      quickselect k lt
    else if k < lt.length + eq.length then
      some p
    else
      quickselect (k - lt.length - eq.length) gt
termination_by xs => xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (by simpa using List.length_filter_le _ rest.attach)
  · exact Nat.lt_succ_of_le (by simpa using List.length_filter_le _ rest.attach)

/-! ### Basic properties of `Sorted` -/

theorem sorted_tail {a : Nat} {xs : List Nat} (h : Sorted (a :: xs)) : Sorted xs := by
  cases h with
  | single _ => exact Sorted.nil
  | cons _ hs => exact hs

theorem sorted_head_le {a : Nat} {xs : List Nat} (h : Sorted (a :: xs)) :
    ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b ys ih =>
    cases h with
    | cons hab hby =>
      intro x hx
      cases hx with
      | head => exact hab
      | tail _ hxy => exact Nat.le_trans hab (ih hby x hxy)

theorem sorted_cons_of_le {a : Nat} {xs : List Nat}
    (hle : ∀ x ∈ xs, a ≤ x) (hs : Sorted xs) : Sorted (a :: xs) := by
  cases xs with
  | nil => exact Sorted.single a
  | cons b ys =>
    exact Sorted.cons (hle b (List.Mem.head ys)) hs

theorem sorted_append {xs ys : List Nat}
    (hxs : Sorted xs) (hys : Sorted ys)
    (hcross : ∀ x ∈ xs, ∀ y ∈ ys, x ≤ y) : Sorted (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons a as ih =>
    have htail : Sorted (as ++ ys) :=
      ih (sorted_tail hxs) (fun x hx y hy => hcross x (List.Mem.tail a hx) y hy)
    apply sorted_cons_of_le _ htail
    intro z hz
    rw [List.mem_append] at hz
    cases hz with
    | inl ha => exact sorted_head_le hxs z ha
    | inr hy => exact hcross a (List.Mem.head as) z hy

theorem sorted_replicate (n a : Nat) : Sorted (List.replicate n a) := by
  induction n with
  | zero => exact Sorted.nil
  | succ k ih =>
    apply sorted_cons_of_le _ ih
    intro x hx
    rw [List.mem_replicate] at hx
    exact Nat.le_of_eq hx.2.symm

/-! ### Properties of `insert` and `sort` -/

theorem insert_mem (x y : Nat) (xs : List Nat) :
    y ∈ insert x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons a as ih =>
    simp only [insert]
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

theorem insert_sorted (x : Nat) {xs : List Nat} (hs : Sorted xs) : Sorted (insert x xs) := by
  induction xs with
  | nil => exact Sorted.single x
  | cons a as ih =>
    simp only [insert]
    split
    · exact Sorted.cons ‹x ≤ a› hs
    · have hlt : a ≤ x := Nat.le_of_lt (Nat.gt_of_not_le ‹¬ x ≤ a›)
      have htail : Sorted (insert x as) := ih (sorted_tail hs)
      apply sorted_cons_of_le _ htail
      intro y hy
      rw [insert_mem] at hy
      cases hy with
      | inl hyx => rw [hyx]; exact hlt
      | inr has => exact sorted_head_le hs y has

theorem sort_sorted (xs : List Nat) : Sorted (sort xs) := by
  induction xs with
  | nil => exact Sorted.nil
  | cons a as ih => exact insert_sorted a ih

theorem count_insert (x y : Nat) (xs : List Nat) :
    (insert x xs).count y = (if x == y then 1 else 0) + xs.count y := by
  induction xs with
  | nil =>
    simp [insert, List.count_cons, Nat.add_comm]
  | cons a as ih =>
    simp only [insert]
    split
    · simp [List.count_cons]
      omega
    · simp [List.count_cons, ih]
      omega

theorem count_sort (xs : List Nat) (y : Nat) : (sort xs).count y = xs.count y := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [sort, count_insert, List.count_cons, ih]
    omega

theorem length_insert (x : Nat) (xs : List Nat) : (insert x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [insert]
    split <;> simp [ih]

theorem length_sort (xs : List Nat) : (sort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [sort, length_insert, ih]

theorem mem_sort {x : Nat} {xs : List Nat} : x ∈ sort xs ↔ x ∈ xs := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_sort]

/-! ### Uniqueness of sorted lists with equal multiplicities -/

theorem sorted_eq_of_count_eq {xs ys : List Nat}
    (hxs : Sorted xs) (hys : Sorted ys)
    (hcnt : ∀ z, xs.count z = ys.count z) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have h := hcnt b
      simp at h
  | cons a as ih =>
    cases ys with
    | nil =>
      have h := hcnt a
      simp at h
    | cons b bs =>
      have ha_in_b : a ∈ b :: bs := by
        rw [← List.count_pos_iff, ← hcnt a, List.count_cons]
        simp
      have hb_in_a : b ∈ a :: as := by
        rw [← List.count_pos_iff, hcnt b, List.count_cons]
        simp
      have hab : a ≤ b := by
        cases hb_in_a with
        | head => exact Nat.le_refl _
        | tail _ h => exact sorted_head_le hxs _ h
      have hba : b ≤ a := by
        cases ha_in_b with
        | head => exact Nat.le_refl _
        | tail _ h => exact sorted_head_le hys _ h
      have heq : a = b := Nat.le_antisymm hab hba
      subst heq
      congr 1
      apply ih (sorted_tail hxs) (sorted_tail hys)
      intro z
      have hz := hcnt z
      simp only [List.count_cons] at hz
      omega

/-! ### 3-way partition and `sort` decomposition -/

theorem count_filter_eq (p : Nat → Bool) (xs : List Nat) (z : Nat) :
    (xs.filter p).count z = if p z then xs.count z else 0 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hpa : p a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons]
      rw [ih]
      by_cases haz : a == z
      · have h : a = z := eq_of_beq haz
        subst h
        simp [hpa]
      · simp [haz]
    | true =>
      simp only [↓reduceIte, List.count_cons]
      rw [ih]
      by_cases haz : a == z
      · have h : a = z := eq_of_beq haz
        subst h
        simp [hpa]
      · simp [haz]

theorem filter_beq_eq_replicate (p : Nat) (xs : List Nat) :
    xs.filter (· == p) = List.replicate (xs.filter (· == p)).length p := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    cases h : (a == p) with
    | false => exact ih
    | true =>
      have hap : a = p := eq_of_beq h
      subst hap
      simp only [↓reduceIte, List.length_cons, List.replicate_succ]
      congr 1

theorem sort_partition (p : Nat) (rest : List Nat) :
    sort (p :: rest) =
      sort (rest.filter (· < p)) ++ (p :: rest.filter (· == p)) ++ sort (rest.filter (· > p)) := by
  let lt := rest.filter (· < p)
  let eq := p :: rest.filter (· == p)
  let gt := rest.filter (· > p)
  have heq_rep : eq = List.replicate eq.length p := by
    show p :: rest.filter (· == p) = List.replicate ((rest.filter (· == p)).length + 1) p
    rw [List.replicate_succ]
    congr 1
    exact filter_beq_eq_replicate p rest
  have hsorted_eq : Sorted eq := by
    rw [heq_rep]
    exact sorted_replicate eq.length p
  have hlt_le_eq : ∀ x ∈ sort lt, ∀ y ∈ eq, x ≤ y := by
    intro x hx y hy
    rw [mem_sort] at hx
    have hxp : x < p := by
      have := (List.mem_filter.mp hx).2
      simpa using this
    rw [heq_rep, List.mem_replicate] at hy
    omega
  have hlt_eq_sorted : Sorted (sort lt ++ eq) :=
    sorted_append (sort_sorted lt) hsorted_eq hlt_le_eq
  have hle_gt : ∀ x ∈ sort lt ++ eq, ∀ y ∈ sort gt, x ≤ y := by
    intro x hx y hy
    rw [mem_sort] at hy
    have hpy : p < y := by
      have := (List.mem_filter.mp hy).2
      simpa using this
    rw [List.mem_append] at hx
    cases hx with
    | inl hxl =>
      rw [mem_sort] at hxl
      have hxp : x < p := by
        have := (List.mem_filter.mp hxl).2
        simpa using this
      omega
    | inr hxe =>
      rw [heq_rep, List.mem_replicate] at hxe
      omega
  have hrhs_sorted : Sorted (sort lt ++ eq ++ sort gt) :=
    sorted_append hlt_eq_sorted (sort_sorted gt) hle_gt
  apply sorted_eq_of_count_eq (sort_sorted (p :: rest)) hrhs_sorted
  intro z
  rw [count_sort, List.count_append, List.count_append, count_sort, count_sort]
  simp only [lt, eq, gt, List.count_cons, count_filter_eq]
  by_cases h1 : z < p
  · have h2 : (z == p) = false := beq_false_of_ne (Nat.ne_of_lt h1)
    have h3 : (p == z) = false := beq_false_of_ne (Nat.ne_of_gt h1)
    have h4 : decide (z > p) = false := decide_eq_false (by omega)
    have h5 : decide (z < p) = true := decide_eq_true h1
    simp [h2, h3, h4, h5]
  · by_cases h2 : z = p
    · subst h2
      simp
    · have h3 : z > p := by omega
      have h4 : (z == p) = false := beq_false_of_ne (Nat.ne_of_gt h3)
      have h5 : (p == z) = false := beq_false_of_ne (Nat.ne_of_lt h3)
      have h6 : decide (z < p) = false := decide_eq_false h1
      have h7 : decide (z > p) = true := decide_eq_true h3
      simp [h4, h5, h6, h7]

/-! ### Main Theorem: Total Correctness of Quickselect -/

theorem quickselect_eq_sort_getElem?_aux (n : Nat) :
    ∀ (xs : List Nat) (k : Nat), xs.length ≤ n → quickselect k xs = (sort xs)[k]? := by
  induction n with
  | zero =>
    intro xs k hlen
    cases xs with
    | nil => simp [quickselect, sort]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs k hlen
    cases xs with
    | nil => simp [quickselect, sort]
    | cons p rest =>
      have hrest : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
      unfold quickselect
      dsimp only
      let lt := rest.filter (· < p)
      let eq := p :: rest.filter (· == p)
      let gt := rest.filter (· > p)
      rw [sort_partition p rest]
      split
      · rename_i hlt
        have hlen_lt : k < (sort lt).length := by rw [length_sort]; exact hlt
        rw [List.append_assoc, List.getElem?_append_left hlen_lt]
        exact ih lt k (Nat.le_trans (List.length_filter_le _ _) hrest)
      · rename_i hlt
        split
        · rename_i hle
          have hlen_lt : (sort lt).length = lt.length := length_sort lt
          have hge : (sort lt).length ≤ k := by rw [hlen_lt]; dsimp only [lt]; omega
          have hlt_sum : k < (sort lt ++ eq).length := by
            rw [List.length_append, hlen_lt]; exact hle
          rw [List.getElem?_append_left hlt_sum, List.getElem?_append_right hge]
          have hidx : k - (sort lt).length < eq.length := by
            rw [hlen_lt]; dsimp only [lt, eq]; omega
          have heq_rep : eq = List.replicate eq.length p := by
            show p :: rest.filter (· == p) = List.replicate ((rest.filter (· == p)).length + 1) p
            rw [List.replicate_succ]
            congr 1
            exact filter_beq_eq_replicate p rest
          rw [List.getElem?_eq_getElem hidx]
          congr 1
          have hmem : eq[k - (sort lt).length]'hidx ∈ List.replicate eq.length p :=
            heq_rep ▸ List.getElem_mem hidx
          rw [List.mem_replicate] at hmem
          exact hmem.2.symm
        · rename_i hle
          have hlen_lt : (sort lt).length = lt.length := length_sort lt
          have hge : (sort lt ++ eq).length ≤ k := by
            rw [List.length_append, hlen_lt]; dsimp only [lt, eq]; omega
          rw [List.getElem?_append_right hge]
          have hsub : k - (sort lt ++ eq).length = k - lt.length - eq.length := by
            rw [List.length_append, hlen_lt]; omega
          rw [hsub]
          exact ih gt (k - lt.length - eq.length) (Nat.le_trans (List.length_filter_le _ _) hrest)

/-- Exact correspondence between `quickselect k xs` and `(sort xs)[k]?` for all `k` and `xs`. -/
theorem quickselect_eq_sort_getElem? (k : Nat) (xs : List Nat) :
    quickselect k xs = (sort xs)[k]? :=
  quickselect_eq_sort_getElem?_aux xs.length xs k (Nat.le_refl _)

/-! ### Order-Statistic Characterization of the `k`-th Element of a Sorted List -/

theorem sorted_filter_lt_le_index {ys : List Nat} (hs : Sorted ys)
    {k : Nat} (hk : k < ys.length) :
    (ys.filter (· < ys[k])).length ≤ k := by
  induction ys generalizing k with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hzero : ∀ x ∈ a :: as, ¬ (x < a) := by
        intro x hx
        cases hx with
        | head => omega
        | tail _ h => have := sorted_head_le hs x h; omega
      have hnil : (a :: as).filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hzero x hx]
      simp [hnil]
    | succ k' =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
      have ih' := ih (sorted_tail hs) hk'
      split <;> simp <;> omega

theorem sorted_filter_le_gt_index {ys : List Nat} (hs : Sorted ys)
    {k : Nat} (hk : k < ys.length) :
    k < (ys.filter (· ≤ ys[k])).length := by
  induction ys generalizing k with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero =>
      simp
    | succ k' =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
      have ha_le : a ≤ as[k'] := sorted_head_le hs as[k'] (List.getElem_mem hk')
      have hdec : decide (a ≤ as[k']) = true := decide_eq_true ha_le
      simp only [hdec, ↓reduceIte, List.length_cons]
      have ih' := ih (sorted_tail hs) hk'
      omega

theorem length_filter_insert (p : Nat → Bool) (x : Nat) (xs : List Nat) :
    ((insert x xs).filter p).length = (if p x then 1 else 0) + (xs.filter p).length := by
  induction xs with
  | nil =>
    simp only [insert, List.filter_cons, List.filter_nil]
    cases p x <;> simp
  | cons a as ih =>
    simp only [insert]
    split
    · simp only [List.filter_cons]
      cases p x <;> cases p a <;> simp <;> omega
    · simp only [List.filter_cons]
      cases p a <;> simp [ih] <;> omega

theorem length_filter_sort (p : Nat → Bool) (xs : List Nat) :
    ((sort xs).filter p).length = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sort, length_filter_insert, List.filter_cons, ih]
    cases p a <;> simp <;> omega

/-- **Hoare's Quickselect Total Correctness Theorem (1961)**:
    For any list `xs : List Nat` and index `k < xs.length`, `quickselect k xs` returns `some v`
    where:
    1. `v = (sort xs)[k]`,
    2. `v ∈ xs`,
    3. at most `k` elements of `xs` are strictly smaller than `v`,
    4. strictly more than `k` elements of `xs` are less than or equal to `v`, and
    5. `sort xs` splits as `left ++ [v] ++ right` with `left.length = k`, all elements of `left`
       at most `v`, and all elements of `right` at least `v`. -/
theorem quickselect_correct (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    let hk' : k < (sort xs).length := by rw [length_sort]; exact hk
    let v := (sort xs)[k]'hk'
    quickselect k xs = some v ∧
    v ∈ xs ∧
    (xs.filter (· < v)).length ≤ k ∧
    k < (xs.filter (· ≤ v)).length ∧
    ∃ left right : List Nat,
      sort xs = left ++ [v] ++ right ∧
      left.length = k ∧
      (∀ x ∈ left, x ≤ v) ∧
      (∀ x ∈ right, v ≤ x) := by
  intro hk' v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [quickselect_eq_sort_getElem?, List.getElem?_eq_getElem hk']
  · exact mem_sort.mp (List.getElem_mem hk')
  · rw [← length_filter_sort]
    exact sorted_filter_lt_le_index (sort_sorted xs) hk'
  · rw [← length_filter_sort]
    exact sorted_filter_le_gt_index (sort_sorted xs) hk'
  · refine ⟨(sort xs).take k, (sort xs).drop (k + 1), ?_, ?_, ?_, ?_⟩
    · have h1 : (sort xs).take k ++ [v] ++ (sort xs).drop (k + 1) =
          (sort xs).take (k + 1) ++ (sort xs).drop (k + 1) := by
        rw [List.take_succ_eq_append_getElem hk']
      rw [h1, List.take_append_drop]
    · exact List.length_take_of_le (Nat.le_of_lt hk')
    · intro x hx
      have hsub : ∀ {ys : List Nat} {j : Nat} (hj : j < ys.length),
          Sorted ys → ∀ y ∈ ys.take j, y ≤ ys[j]'hj := by
        intro ys
        induction ys with
        | nil => intro j hj; cases hj
        | cons a as ih =>
          intro j hj hs y hy
          cases j with
          | zero => simp at hy
          | succ j' =>
            simp only [List.take_succ_cons, List.mem_cons] at hy
            simp only [List.getElem_cons_succ]
            have hj' : j' < as.length := Nat.lt_of_succ_lt_succ hj
            cases hy with
            | inl hya => rw [hya]; exact sorted_head_le hs as[j'] (List.getElem_mem hj')
            | inr hmem => exact ih hj' (sorted_tail hs) y hmem
      exact hsub hk' (sort_sorted xs) x hx
    · intro x hx
      have hsub : ∀ {ys : List Nat} {j : Nat} (hj : j < ys.length),
          Sorted ys → ∀ y ∈ ys.drop (j + 1), ys[j]'hj ≤ y := by
        intro ys
        induction ys with
        | nil => intro j hj; cases hj
        | cons a as ih =>
          intro j hj hs y hy
          cases j with
          | zero =>
            simp only [List.drop_succ_cons, List.drop_zero] at hy
            exact sorted_head_le hs y hy
          | succ j' =>
            simp only [List.drop_succ_cons] at hy
            simp only [List.getElem_cons_succ]
            exact ih (Nat.lt_of_succ_lt_succ hj) (sorted_tail hs) y hy
      exact hsub hk' (sort_sorted xs) x hx

end Algorithms.SelectionQuickselect

#print axioms Algorithms.SelectionQuickselect.quickselect_eq_sort_getElem?
#print axioms Algorithms.SelectionQuickselect.quickselect_correct
