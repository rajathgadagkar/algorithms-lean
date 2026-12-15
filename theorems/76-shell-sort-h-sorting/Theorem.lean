/-
  Theorem 76: Shellsort — h-Sorted Invariance (Pratt–Knuth) & Total Correctness
  Shell (1959), Pratt (1971), Knuth TAOCP Vol. 3 Theorem 5.2.1K

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.ShellSort

/-! ## Core Definitions -/

/-- A list is sorted (non-decreasing) if every adjacent pair is ordered. -/
def Sorted (xs : List Nat) : Prop :=
  ∀ i, (h : i + 1 < xs.length) → xs[i]'(by omega) ≤ xs[i + 1]'h

/-- A list is `h`-sorted if every pair of elements at distance `h` is ordered. -/
def HSorted (h : Nat) (xs : List Nat) : Prop :=
  ∀ i, (hi : i + h < xs.length) → xs[i]'(by omega) ≤ xs[i + h]'hi

/-- Two lists are permutations if they have the same multiplicity for every element. -/
def Perm (xs ys : List Nat) : Prop :=
  ∀ v, xs.count v = ys.count v

/-- Standard insertion of a natural number into a sorted list. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

/-- Standard insertion sort. -/
def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (insertionSort xs)

/-- Number of elements in the residue class `m (mod h)` of a list of length `n`. -/
def classLen (n h m : Nat) : Nat :=
  if m < n then (n - 1 - m) / h + 1 else 0

private theorem classLen_index_lt {n h m j : Nat} (_hh : h > 0) (hj : j < classLen n h m) :
    m + j * h < n := by
  unfold classLen at hj
  split at hj
  · rename_i hm
    have h1 : j ≤ (n - 1 - m) / h := by omega
    have h2 : j * h ≤ (n - 1 - m) / h * h := Nat.mul_le_mul_right h h1
    have h3 : (n - 1 - m) / h * h ≤ n - 1 - m := by
      have := Nat.div_mul_le_self (n - 1 - m) h
      exact this
    omega
  · omega

private theorem div_lt_classLen {n h i : Nat} (hh : h > 0) (hi : i < n) :
    i / h < classLen n h (i % h) := by
  unfold classLen
  have hmod : i % h < h := Nat.mod_lt i hh
  have hmod_le : i % h ≤ i := Nat.mod_le i h
  have hmod_lt : i % h < n := by omega
  simp only [hmod_lt, ↓reduceIte]
  have hdiv : i = h * (i / h) + i % h := (Nat.div_add_mod i h).symm
  have h1 : h * (i / h) ≤ n - 1 - i % h := by omega
  have h2 : i / h ≤ (n - 1 - i % h) / h := by
    have := Nat.div_le_div_right (c := h) h1
    rw [Nat.mul_div_cancel_left _ hh] at this
    exact this
  omega

/-- Extract the subsequence of `xs` at indices `m, m + h, m + 2h, ...`. -/
def extractClass (h m : Nat) (xs : List Nat) : List Nat :=
  if hh : h > 0 then
    List.ofFn fun (j : Fin (classLen xs.length h m)) =>
      xs[m + j.val * h]'(classLen_index_lt hh j.isLt)
  else []

/-! ## Basic Properties of Insertion Sort -/

theorem insert_length (x : Nat) (xs : List Nat) :
    (insert x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insert]
    split <;> simp [ih]

theorem insertionSort_length (xs : List Nat) :
    (insertionSort xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [insertionSort, insert_length, ih]

theorem insert_count (x v : Nat) (xs : List Nat) :
    (insert x xs).count v = (if x == v then 1 else 0) + xs.count v := by
  induction xs with
  | nil => simp [insert, List.count_cons]
  | cons y ys ih =>
    simp only [insert]
    split
    · simp [List.count_cons]; omega
    · simp [List.count_cons, ih]; omega

theorem insertionSort_count (xs : List Nat) (v : Nat) :
    (insertionSort xs).count v = xs.count v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [insertionSort, insert_count, List.count_cons, ih]
    omega

theorem insertionSort_perm (xs : List Nat) : Perm (insertionSort xs) xs :=
  fun v => insertionSort_count xs v

private theorem sorted_cons_iff {x : Nat} {xs : List Nat} :
    Sorted (x :: xs) ↔ (∀ h : 0 < xs.length, x ≤ xs[0]'h) ∧ Sorted xs := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · intro h0
      exact hs 0 (by simp; omega)
    · intro i hi
      exact hs (i + 1) (by simp; omega)
  · rintro ⟨hhead, htail⟩ i hi
    cases i with
    | zero =>
      exact hhead (by simp at hi; omega)
    | succ i =>
      exact htail i (by simp at hi; omega)

private theorem sorted_le_of_le {xs : List Nat} (hs : Sorted xs) :
    ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i]'hi ≤ xs[j]'hj := by
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 : i + d < xs.length := by omega
    have h2 : xs[i]'hi ≤ xs[i + d]'h1 := ih h1 (by omega)
    have h3 : xs[i + d]'h1 ≤ xs[i + d + 1]'hj := hs (i + d) hj
    exact Nat.le_trans h2 h3

private theorem insert_head_ge {x a : Nat} {xs : List Nat}
    (hx : a ≤ x) (hxs : ∀ h : 0 < xs.length, a ≤ xs[0]'h) :
    ∀ h : 0 < (insert x xs).length, a ≤ (insert x xs)[0]'h := by
  cases xs with
  | nil => intro _; exact hx
  | cons y ys =>
    intro h
    simp only [insert]
    split
    · exact hx
    · exact hxs (by simp)

theorem insert_sorted (x : Nat) {xs : List Nat} (hs : Sorted xs) :
    Sorted (insert x xs) := by
  induction xs with
  | nil =>
    intro i hi
    simp [insert] at hi
  | cons y ys ih =>
    rw [sorted_cons_iff] at hs
    simp only [insert]
    split
    · rename_i hxy
      rw [sorted_cons_iff]
      refine ⟨fun _ => hxy, ?_⟩
      rw [sorted_cons_iff]
      exact hs
    · rename_i hxy
      have hyx : y ≤ x := by omega
      rw [sorted_cons_iff]
      exact ⟨insert_head_ge hyx hs.1, ih hs.2⟩

theorem insertionSort_sorted (xs : List Nat) : Sorted (insertionSort xs) := by
  induction xs with
  | nil =>
    intro i hi
    simp [insertionSort] at hi
  | cons x xs ih =>
    exact insert_sorted x ih

/-! ## h-Sorting and Shellsort Definitions -/

/-- `h`-sort a list by sorting each residue class modulo `h` with insertion sort. -/
def hSort (h : Nat) (xs : List Nat) : List Nat :=
  if hh : h > 0 then
    List.ofFn fun (i : Fin xs.length) =>
      let cls := insertionSort (extractClass h (i.val % h) xs)
      cls[i.val / h]'(by
        rw [insertionSort_length]
        simp only [extractClass, hh, ↓reduceDIte, List.length_ofFn]
        exact div_lt_classLen hh i.isLt)
  else xs

/-- Shellsort: apply `hSort` sequentially for each gap in `gaps`. -/
def shellSort (gaps : List Nat) (xs : List Nat) : List Nat :=
  gaps.foldl (fun acc h => hSort h acc) xs

theorem hSort_length (h : Nat) (xs : List Nat) :
    (hSort h xs).length = xs.length := by
  unfold hSort
  split
  · simp [List.length_ofFn]
  · rfl

theorem extractClass_length {h : Nat} (hh : h > 0) (m : Nat) (xs : List Nat) :
    (extractClass h m xs).length = classLen xs.length h m := by
  simp [extractClass, hh, List.length_ofFn]

theorem extractClass_getElem {h : Nat} (hh : h > 0) (m : Nat) (xs : List Nat)
    (j : Nat) (hj : j < (extractClass h m xs).length) :
    (extractClass h m xs)[j]'hj =
      xs[m + j * h]'(classLen_index_lt hh (by rwa [extractClass_length hh] at hj)) := by
  simp [extractClass, hh]

theorem hSort_getElem {h : Nat} (hh : h > 0) (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (hSort h xs)[i]'(by rw [hSort_length]; exact hi) =
      (insertionSort (extractClass h (i % h) xs))[i / h]'(by
        rw [insertionSort_length, extractClass_length hh]
        exact div_lt_classLen hh hi) := by
  simp [hSort, hh]

/-! ## Result (1): h-Sort Correctness (HSorted & Permutation) -/

/-- After `hSort h xs` (with `h > 0`), the list is `h`-sorted. -/
theorem hSort_hSorted {h : Nat} (hh : h > 0) (xs : List Nat) :
    HSorted h (hSort h xs) := by
  intro i hi
  have hi_len : i + h < xs.length := by rwa [hSort_length] at hi
  have hi_lt : i < xs.length := by omega
  rw [hSort_getElem hh xs i hi_lt, hSort_getElem hh xs (i + h) hi_len]
  have hmod : (i + h) % h = i % h := Nat.add_mod_right i h
  have hdiv : (i + h) / h = i / h + 1 := Nat.add_div_right i hh
  have hcls_sorted := insertionSort_sorted (extractClass h (i % h) xs)
  have hstep : (insertionSort (extractClass h (i % h) xs))[i / h]'(by
      rw [insertionSort_length, extractClass_length hh]; exact div_lt_classLen hh hi_lt)
    ≤ (insertionSort (extractClass h (i % h) xs))[i / h + 1]'(by
      rw [insertionSort_length, extractClass_length hh]
      rw [← hdiv, ← hmod]
      exact div_lt_classLen hh hi_len) := by
    exact hcls_sorted (i / h) _
  have heq : (insertionSort (extractClass h ((i + h) % h) xs))[(i + h) / h]'(by
      rw [insertionSort_length, extractClass_length hh]; exact div_lt_classLen hh hi_len)
    = (insertionSort (extractClass h (i % h) xs))[i / h + 1]'(by
      rw [insertionSort_length, extractClass_length hh]
      rw [← hdiv, ← hmod]
      exact div_lt_classLen hh hi_len) := by
    simp only [hmod, hdiv]
  rw [heq]
  exact hstep

/-- Sum of `f m` for `m = 0, ..., k - 1`. -/
private def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumNat f k + f k

private theorem sumNat_congr {f g : Nat → Nat} {k : Nat}
    (h : ∀ m, m < k → f m = g m) : sumNat f k = sumNat g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

private theorem sumNat_add_single {f g : Nat → Nat} {k m₀ d : Nat}
    (hm₀ : m₀ < k)
    (hmatch : g m₀ = f m₀ + d)
    (hother : ∀ m, m < k → m ≠ m₀ → g m = f m) :
    sumNat g k = sumNat f k + d := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    by_cases hk : k = m₀
    · subst hk
      rw [hmatch, sumNat_congr (fun m hm => hother m (by omega) (by omega))]
      omega
    · have hm₀' : m₀ < k := by omega
      rw [hother k (by omega) hk, ih hm₀' (fun m hm hne => hother m (by omega) hne)]
      omega

private theorem classLen_succ {n h m : Nat} (hh : h > 0) (hm : m < h) :
    classLen (n + 1) h m =
      if m = n % h then classLen n h m + 1 else classLen n h m := by
  unfold classLen
  by_cases hmn : m < n
  · have hmn1 : m < n + 1 := by omega
    simp only [hmn, hmn1, ↓reduceIte]
    have hsub : n + 1 - 1 - m = n - m := by omega
    have hsub2 : n - 1 - m + 1 = n - m := by omega
    rw [hsub]
    split
    · rename_i heq
      have hdiv : h ∣ (n - m) := by
        have h1 : n = h * (n / h) + n % h := (Nat.div_add_mod n h).symm
        rw [← heq] at h1
        exact ⟨n / h, by omega⟩
      obtain ⟨q, hq⟩ := hdiv
      have hq_pos : q > 0 := by
        cases q with
        | zero => omega
        | succ _ => omega
      have h1 : (n - m) / h = q := by rw [hq, Nat.mul_div_cancel_left _ hh]
      have h2 : (n - 1 - m) / h = q - 1 := by
        have hEq : n - 1 - m = h * (q - 1) + (h - 1) := by
          cases q with
          | zero => omega
          | succ q' =>
            have hq' : n - m = h * q' + h := by
              rw [hq, Nat.mul_add, Nat.mul_one]
            simp only [Nat.add_sub_cancel]
            omega
        rw [hEq, Nat.mul_add_div hh]
        have : (h - 1) / h = 0 := Nat.div_eq_of_lt (by omega)
        omega
      omega
    · rename_i hne
      have hndiv : (n - m) % h ≠ 0 := by
        intro hzero
        have h1 : n - m = h * ((n - m) / h) := by
          have := Nat.div_add_mod (n - m) h; omega
        have : n % h = m % h := by
          have h2 : n = m + h * ((n - m) / h) := by omega
          rw [h2, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt hm] at this
        exact hne this.symm
      have h1 : (n - 1 - m) / h = (n - m) / h := by
        have hmod_pos : (n - m) % h > 0 := by omega
        have hEq : n - 1 - m = h * ((n - m) / h) + ((n - m) % h - 1) := by
          have := Nat.div_add_mod (n - m) h; omega
        rw [hEq, Nat.mul_add_div hh]
        have : ((n - m) % h - 1) / h = 0 := by
          apply Nat.div_eq_of_lt
          have := Nat.mod_lt (n - m) hh
          omega
        omega
      omega
  · by_cases hmeq : m = n
    · subst hmeq
      have hm_lt1 : m < m + 1 := by omega
      have hmod_eq : m % h = m := Nat.mod_eq_of_lt hm
      simp only [hmn, hm_lt1, hmod_eq, ↓reduceIte]
      have : (m + 1 - 1 - m) / h = 0 := by simp
      omega
    · have hnot1 : ¬ (m < n + 1) := by omega
      have hne : m ≠ n % h := by
        intro heq
        have : n % h ≤ n := Nat.mod_le n h
        omega
      simp [hmn, hnot1, hne]

private theorem extractClass_snoc {h m : Nat} (hh : h > 0) (hm : m < h)
    (xs : List Nat) (x : Nat) :
    extractClass h m (xs ++ [x]) =
      if m = xs.length % h then extractClass h m xs ++ [x] else extractClass h m xs := by
  split
  · rename_i heq
    apply List.ext_getElem
    · simp only [extractClass_length hh, List.length_append, List.length_singleton]
      rw [classLen_succ hh hm]
      simp [heq]
    · intro j hj1 hj2
      rw [extractClass_getElem hh]
      have hlen1 : (extractClass h m xs).length = classLen xs.length h m :=
        extractClass_length hh m xs
      by_cases hlt : j < (extractClass h m xs).length
      · rw [List.getElem_append_left hlt, extractClass_getElem hh]
        have hidx : m + j * h < xs.length := classLen_index_lt hh (by rwa [← hlen1])
        rw [List.getElem_append_left hidx]
      · have hj_eq : j = (extractClass h m xs).length := by
          simp only [List.length_append, List.length_singleton] at hj2
          omega
        have hcl_eq : classLen xs.length h m = xs.length / h := by
          unfold classLen
          by_cases hlt' : m < xs.length
          · simp only [hlt', ↓reduceIte]
            have h1 : xs.length = h * (xs.length / h) + m := by
              have := Nat.div_add_mod xs.length h; omega
            have hq : xs.length / h > 0 := by
              cases hq0 : xs.length / h with
              | zero => rw [hq0, Nat.mul_zero, Nat.zero_add] at h1; omega
              | succ _ => omega
            have hsub : xs.length - 1 - m = h * (xs.length / h - 1) + (h - 1) := by
              cases hq' : xs.length / h with
              | zero => omega
              | succ q' =>
                rw [hq', Nat.mul_add, Nat.mul_one] at h1
                simp only [Nat.add_sub_cancel]
                omega
            rw [hsub, Nat.mul_add_div hh]
            have : (h - 1) / h = 0 := Nat.div_eq_of_lt (by omega)
            omega
          · simp only [hlt', ↓reduceIte]
            have h1 : xs.length % h ≤ xs.length := Nat.mod_le xs.length h
            have h2 : xs.length = m := by omega
            rw [h2]
            exact (Nat.div_eq_of_lt hm).symm
        have hidx : m + j * h = xs.length := by
          rw [hj_eq, hlen1, hcl_eq]
          have := Nat.div_add_mod xs.length h
          rw [Nat.mul_comm]
          omega
        rw [List.getElem_append_right (by omega : xs.length ≤ m + j * h)]
        rw [List.getElem_append_right (by omega : (extractClass h m xs).length ≤ j)]
        simp [hj_eq]
  · rename_i hne
    apply List.ext_getElem
    · simp only [extractClass_length hh, List.length_append, List.length_singleton]
      rw [classLen_succ hh hm]
      simp [hne]
    · intro j hj1 hj2
      rw [extractClass_getElem hh, extractClass_getElem hh]
      have hidx : m + j * h < xs.length :=
        classLen_index_lt hh (by rwa [extractClass_length hh] at hj2)
      rw [List.getElem_append_left hidx]

private theorem list_eq_nil_or_snoc (xs : List Nat) :
    xs = [] ∨ ∃ ys x, xs = ys ++ [x] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    rcases ih with rfl | ⟨ys, x, rfl⟩
    · exact Or.inr ⟨[], a, rfl⟩
    · exact Or.inr ⟨a :: ys, x, rfl⟩

private theorem list_snoc_ind {P : List Nat → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List Nat) : P xs := by
  suffices ∀ n (l : List Nat), l.length = n → P l from this xs.length xs rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => exact hnil
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl
    rcases list_eq_nil_or_snoc l with rfl | ⟨ys, x, rfl⟩
    · simp at hl
    · apply hsnoc
      apply ih
      simp at hl
      omega

private theorem count_eq_sum_extractClass {h : Nat} (hh : h > 0) (xs : List Nat) (v : Nat) :
    xs.count v = sumNat (fun m => (extractClass h m xs).count v) h := by
  induction xs using list_snoc_ind with
  | hnil =>
    have hzero : ∀ k, sumNat (fun m => (extractClass h m []).count v) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumNat, ih, Nat.zero_add]
        have : extractClass h k [] = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [extractClass_length hh]
          simp [classLen]
        simp [this]
    simp [hzero]
  | hsnoc xs x ih =>
    rw [List.count_append, List.count_singleton, ih]
    have hmod_lt : xs.length % h < h := Nat.mod_lt xs.length hh
    symm
    apply sumNat_add_single (m₀ := xs.length % h) (d := if x == v then 1 else 0) hmod_lt
    · rw [extractClass_snoc hh hmod_lt]
      simp [List.count_append, List.count_singleton]
    · intro m hm hne
      rw [extractClass_snoc hh hm]
      simp [hne]

private theorem extractClass_hSort {h : Nat} (hh : h > 0) {m : Nat} (hm : m < h) (xs : List Nat) :
    extractClass h m (hSort h xs) = insertionSort (extractClass h m xs) := by
  apply List.ext_getElem
  · rw [extractClass_length hh, hSort_length, insertionSort_length, extractClass_length hh]
  · intro j hj1 hj2
    rw [extractClass_getElem hh]
    have hidx : m + j * h < xs.length := by
      rw [extractClass_length hh, hSort_length] at hj1
      exact classLen_index_lt hh hj1
    rw [hSort_getElem hh xs (m + j * h) hidx]
    have hmod : (m + j * h) % h = m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
    have hdiv : (m + j * h) / h = j := by
      rw [Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hm, Nat.zero_add]
    simp only [hmod, hdiv]

/-- `hSort h xs` is a permutation of `xs`. -/
theorem hSort_perm (h : Nat) (xs : List Nat) : Perm (hSort h xs) xs := by
  intro v
  by_cases hh : h > 0
  · rw [count_eq_sum_extractClass hh (hSort h xs) v, count_eq_sum_extractClass hh xs v]
    apply sumNat_congr
    intro m hm
    rw [extractClass_hSort hh hm xs, insertionSort_count]
  · simp [hSort, hh]

/-! ## Result (2): Equivalence of 1-Sorted and Sorted -/

/-- A list is `1`-sorted if and only if it is `Sorted`. -/
theorem hSorted_one_iff_sorted (xs : List Nat) : HSorted 1 xs ↔ Sorted xs :=
  Iff.rfl

/-! ## Result (3): Pratt–Knuth Invariance Theorem -/

/-- Count elements of `xs` that are `≤ v`. -/
private def countLE (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x ≤ v then 1 else 0) + countLE v xs

private theorem countLE_le_length (v : Nat) (xs : List Nat) :
    countLE v xs ≤ xs.length := by
  induction xs with
  | nil => simp [countLE]
  | cons x xs ih =>
    simp only [countLE, List.length_cons]
    split <;> omega

private theorem countLE_append (v : Nat) (xs ys : List Nat) :
    countLE v (xs ++ ys) = countLE v xs + countLE v ys := by
  induction xs with
  | nil => simp [countLE]
  | cons x xs ih => simp [countLE, ih, Nat.add_assoc]

private theorem countLE_insert (v x : Nat) (xs : List Nat) :
    countLE v (insert x xs) = (if x ≤ v then 1 else 0) + countLE v xs := by
  induction xs with
  | nil => simp [insert, countLE]
  | cons y ys ih =>
    simp only [insert]
    split
    · simp [countLE]
    · simp only [countLE, ih]; omega

private theorem countLE_insertionSort (v : Nat) (xs : List Nat) :
    countLE v (insertionSort xs) = countLE v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [insertionSort, countLE_insert, countLE, ih]

private theorem countLE_le_drop (v c : Nat) (xs : List Nat) :
    countLE v xs ≤ c + countLE v (xs.drop c) := by
  have h0 : countLE v xs = countLE v (xs.take c) + countLE v (xs.drop c) := by
    rw [← countLE_append, List.take_append_drop]
  have h1 : countLE v (xs.take c) ≤ (xs.take c).length := countLE_le_length v (xs.take c)
  have h2 : (xs.take c).length ≤ c := List.length_take_le c xs
  omega

private theorem countLE_le_of_pointwise {v : Nat} {xs ys : List Nat}
    (hlen : ys.length ≤ xs.length)
    (hpt : ∀ t, (ht : t < ys.length) → xs[t]'(by omega) ≤ ys[t]'ht) :
    countLE v ys ≤ countLE v xs := by
  induction ys generalizing xs with
  | nil => simp [countLE]
  | cons y ys ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [countLE]
      have h0 : x ≤ y := hpt 0 (by simp)
      have hrest : countLE v ys ≤ countLE v xs :=
        ih (by simp at hlen; omega) (fun t ht => hpt (t + 1) (by simp; omega))
      split <;> split <;> omega

private theorem sorted_countLE_ge {xs : List Nat} (hs : Sorted xs)
    {r : Nat} (hr : r < xs.length) :
    r + 1 ≤ countLE (xs[r]'hr) xs := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero =>
      simp [countLE]
    | succ r =>
      rw [sorted_cons_iff] at hs
      have hr' : r < xs.length := by simp at hr; omega
      have hih : r + 1 ≤ countLE (xs[r]'hr') xs := ih hs.2 hr'
      have hxle : x ≤ xs[r]'hr' := by
        have h0 : x ≤ xs[0]'(by omega) := hs.1 (by omega)
        have h1 : xs[0]'(by omega) ≤ xs[r]'hr' := sorted_le_of_le hs.2 (by omega) hr' (by omega)
        exact Nat.le_trans h0 h1
      simp only [List.getElem_cons_succ, countLE, hxle, ↓reduceIte]
      omega

private theorem sorted_getElem_le_of_countLE {xs : List Nat} (hs : Sorted xs)
    {r v : Nat} (hr : r < xs.length) (hcnt : r + 1 ≤ countLE v xs) :
    xs[r]'hr ≤ v := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.getElem_cons_zero]
      by_cases hxv : x ≤ v
      · exact hxv
      · exfalso
        have hall : ∀ y, y ∈ x :: xs → ¬ (y ≤ v) := by
          intro y hy
          rw [List.mem_iff_getElem] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have hxj : (x :: xs)[0]'(by simp) ≤ (x :: xs)[j]'hj :=
            sorted_le_of_le hs (i := 0) (j := j) (by simp) hj (Nat.zero_le j)
          simp only [List.getElem_cons_zero] at hxj
          omega
        have hzero : ∀ l : List Nat, (∀ y, y ∈ l → ¬ (y ≤ v)) → countLE v l = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a as iha =>
            have ha : ¬ (a ≤ v) := hl a (by simp)
            simp [countLE, ha, iha (fun y hy => hl y (by simp [hy]))]
        have := hzero (x :: xs) hall
        omega
    | succ r =>
      rw [sorted_cons_iff] at hs
      simp only [countLE] at hcnt
      have hr' : r < xs.length := by simp at hr; omega
      have hcnt' : r + 1 ≤ countLE v xs := by
        split at hcnt <;> omega
      exact ih hs.2 hr' hcnt'

/-- **Pratt–Knuth Invariance Theorem**: `h`-sorting a `k`-sorted list preserves `k`-sortedness. -/
theorem hSort_preserves_hSorted {h k : Nat} (xs : List Nat) (hk : HSorted k xs) :
    HSorted k (hSort h xs) := by
  by_cases hh : h > 0
  · intro i hi
    have hik_len : i + k < xs.length := by rwa [hSort_length] at hi
    have hi_len : i < xs.length := by omega
    rw [hSort_getElem hh xs i hi_len, hSort_getElem hh xs (i + k) hik_len]
    let A := extractClass h (i % h) xs
    let B := extractClass h ((i + k) % h) xs
    let r := i / h
    let c := (i % h + k) / h
    have hs_eq : (i + k) / h = r + c := by
      have h1 : i = i % h + r * h := by
        have := Nat.div_add_mod i h
        dsimp only [r]
        rw [Nat.mul_comm]; omega
      have h2 : i + k = (i % h + k) + r * h := by omega
      rw [h2, Nat.add_mul_div_right _ _ hh]
      omega
    have hr_lt : r < (insertionSort A).length := by
      rw [insertionSort_length, extractClass_length hh]
      exact div_lt_classLen hh hi_len
    have hrc_lt : (i + k) / h < (insertionSort B).length := by
      rw [insertionSort_length, extractClass_length hh]
      exact div_lt_classLen hh hik_len
    let v := (insertionSort B)[(i + k) / h]'hrc_lt
    -- Step 1: r + c + 1 ≤ countLE v B
    have h1 : r + c + 1 ≤ countLE v B := by
      have hge := sorted_countLE_ge (insertionSort_sorted B) hrc_lt
      rw [countLE_insertionSort] at hge
      change (i + k) / h + 1 ≤ countLE v B at hge
      omega
    -- Step 2: countLE v B ≤ c + countLE v (B.drop c)
    have h2 : countLE v B ≤ c + countLE v (B.drop c) := countLE_le_drop v c B
    -- Step 3: countLE v (B.drop c) ≤ countLE v A
    have hmod_eq : (i + k) % h = (i % h + k) % h := by
      simp [Nat.add_mod]
    have hshift : ∀ t, (i + k) % h + (t + c) * h = (i % h + t * h) + k := by
      intro t
      have hdiv_mod : i % h + k = h * c + (i % h + k) % h := (Nat.div_add_mod (i % h + k) h).symm
      rw [hmod_eq, Nat.add_mul, Nat.mul_comm c h]
      omega
    have hlen_drop : (B.drop c).length ≤ A.length := by
      rw [List.length_drop, extractClass_length hh, extractClass_length hh]
      by_cases hpos : classLen xs.length h ((i + k) % h) ≤ c
      · omega
      · let t0 := classLen xs.length h ((i + k) % h) - 1 - c
        have ht0 : t0 + c < classLen xs.length h ((i + k) % h) := by omega
        have hidx_b : (i + k) % h + (t0 + c) * h < xs.length := classLen_index_lt hh ht0
        have hidx_a : i % h + t0 * h < xs.length := by
          have := hshift t0; omega
        have hlt_a : t0 < classLen xs.length h (i % h) := by
          have hdiv := div_lt_classLen hh hidx_a
          have hm : (i % h + t0 * h) % h = i % h := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
          have hd : (i % h + t0 * h) / h = t0 := by
            rw [Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt (Nat.mod_lt i hh), Nat.zero_add]
          rw [hm, hd] at hdiv
          exact hdiv
        omega
    have h3 : countLE v (B.drop c) ≤ countLE v A := by
      apply countLE_le_of_pointwise hlen_drop
      intro t ht
      have htc : t + c < B.length := by rw [List.length_drop] at ht; omega
      have htc' : c + t < B.length := by omega
      rw [List.getElem_drop]
      have hBeq : B[c + t]'htc' = B[t + c]'htc := by congr 1; omega
      rw [hBeq, extractClass_getElem hh, extractClass_getElem hh]
      have hidx_b : (i + k) % h + (t + c) * h < xs.length :=
        classLen_index_lt hh (by rwa [extractClass_length hh] at htc)
      have hidx_ak : (i % h + t * h) + k < xs.length := by
        rw [← hshift t]; exact hidx_b
      have hstep := hk (i % h + t * h) hidx_ak
      have heq_idx : xs[(i + k) % h + (t + c) * h]'hidx_b = xs[(i % h + t * h) + k]'hidx_ak := by
        congr 1; exact hshift t
      rw [heq_idx]
      exact hstep
    -- Step 4: combine to get r + 1 ≤ countLE v (insertionSort A), hence (insertionSort A)[r] ≤ v
    have h4 : r + 1 ≤ countLE v (insertionSort A) := by
      rw [countLE_insertionSort]
      omega
    exact sorted_getElem_le_of_countLE (insertionSort_sorted A) hr_lt h4
  · simp [hSort, hh]
    exact hk

/-! ## Result (4): Shellsort Total Correctness -/

/-- `shellSort` preserves permutation for any gap sequence. -/
theorem shellSort_perm (gaps : List Nat) (xs : List Nat) :
    Perm (shellSort gaps xs) xs := by
  induction gaps generalizing xs with
  | nil => intro v; rfl
  | cons h hs ih =>
    intro v
    have hstep : shellSort (h :: hs) xs = shellSort hs (hSort h xs) := rfl
    rw [hstep, ih (hSort h xs) v, hSort_perm h xs v]

/-- If `1` appears anywhere in `gaps`, `shellSort gaps xs` is `Sorted`
    (by Pratt–Knuth invariance, `1`-sortedness is preserved by all subsequent passes). -/
theorem shellSort_sorted_of_mem_one {gaps : List Nat} (h1 : 1 ∈ gaps) (xs : List Nat) :
    Sorted (shellSort gaps xs) := by
  induction gaps generalizing xs with
  | nil => cases h1
  | cons h hs ih =>
    simp only [shellSort, List.foldl_cons]
    cases h1 with
    | head =>
      -- h = 1: hSort 1 xs is 1-sorted, and all subsequent passes preserve 1-sortedness
      have h1s : HSorted 1 (hSort 1 xs) := hSort_hSorted (by omega) xs
      have hpres : ∀ gs ys, HSorted 1 ys → HSorted 1 (shellSort gs ys) := by
        intro gs
        induction gs with
        | nil => intro ys hy; exact hy
        | cons g gs' ihg =>
          intro ys hy
          exact ihg (hSort g ys) (hSort_preserves_hSorted ys hy)
      exact (hSorted_one_iff_sorted _).mp (hpres hs (hSort 1 xs) h1s)
    | tail _ hmem =>
      exact ih hmem (hSort h xs)

/-- **Shellsort Total Correctness**: for any gap sequence ending in `1`,
    `shellSort gaps xs` is sorted and a permutation of `xs`. -/
theorem shellSort_correct {gaps : List Nat} (hlast : gaps.getLast? = some 1) (xs : List Nat) :
    Sorted (shellSort gaps xs) ∧ Perm (shellSort gaps xs) xs := by
  have h1 : 1 ∈ gaps := List.mem_of_getLast? hlast
  exact ⟨shellSort_sorted_of_mem_one h1 xs, shellSort_perm gaps xs⟩

end Algorithms.ShellSort

#print axioms Algorithms.ShellSort.hSort_hSorted
#print axioms Algorithms.ShellSort.hSort_perm
#print axioms Algorithms.ShellSort.hSorted_one_iff_sorted
#print axioms Algorithms.ShellSort.hSort_preserves_hSorted
#print axioms Algorithms.ShellSort.shellSort_correct
