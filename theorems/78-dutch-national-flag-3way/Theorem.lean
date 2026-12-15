namespace Algorithms.DutchNationalFlag

/-!
# Dijkstra's Dutch National Flag (3-Way Partitioning)

Formalization of Edsger W. Dijkstra's single-pass 3-way partitioning algorithm
(Dijkstra, *A Discipline of Programming*, 1976).

Given a list of elements colored `red`, `white`, or `blue`, the algorithm
maintains three indices `lo ≤ mid ≤ hi` partitioning the sequence into:
- `[0, lo)`      : `red`
- `[lo, mid)`    : `white`
- `[mid, hi)`    : unclassified
- `[hi, n)`      : `blue`

We prove:
1. Preservation of the 3-way loop invariant at every step.
2. Exact termination in `n` steps (`dnfSteps (DNFState.init xs) = xs.length`).
3. Partitioned and sorted output under `red ≤ white ≤ blue`.
4. Exact multiplicity / permutation preservation.
-/

inductive Color where
  | red
  | white
  | blue
  deriving DecidableEq, Repr

def Color.rank : Color → Nat
  | .red   => 0
  | .white => 1
  | .blue  => 2

def Color.le (a b : Color) : Prop :=
  a.rank ≤ b.rank

instance : LE Color where
  le := Color.le

theorem color_le_refl (c : Color) : c ≤ c :=
  Nat.le_refl _

theorem color_le_trans {a b c : Color} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le_trans hab hbc

theorem color_le_antisymm {a b : Color} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  have h1 : a.rank ≤ b.rank := hab
  have h2 : b.rank ≤ a.rank := hba
  cases a <;> cases b <;> simp [Color.rank] at h1 h2 ⊢

theorem red_le_white : Color.red ≤ Color.white := Nat.zero_le 1

theorem white_le_blue : Color.white ≤ Color.blue := Nat.le_succ 1

theorem red_le_blue : Color.red ≤ Color.blue := Nat.zero_le 2

inductive Sorted : List Color → Prop where
  | nil : Sorted []
  | singleton (c : Color) : Sorted [c]
  | cons {a b : Color} {xs : List Color} (hab : a ≤ b) (h : Sorted (b :: xs)) :
      Sorted (a :: b :: xs)

def Perm (xs ys : List Color) : Prop :=
  ∀ c : Color, xs.count c = ys.count c

/-! ## Elementary list-set and swap lemmas -/

theorem lt_length_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge =>
      rw [List.getElem?_eq_none hge] at h
      cases h

theorem getElem?_set_eq {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    (xs.set i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.set_cons_succ, List.getElem?_cons_succ]
          exact ih i (by simp at hi; omega)

theorem getElem?_set_ne {α : Type} (xs : List α) (i j : Nat) (v : α) (hne : i ≠ j) :
    (xs.set i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero =>
          cases j with
          | zero => contradiction
          | succ j => simp
      | succ i =>
          cases j with
          | zero => simp
          | succ j =>
              simp only [List.set_cons_succ, List.getElem?_cons_succ]
              exact ih i j (by omega)

theorem count_set_add (xs : List Color) (i : Nat) (v c : Color) (hi : i < xs.length) :
    (xs.set i v).count c + (if xs[i] = c then 1 else 0) =
    xs.count c + (if v = c then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons]
          by_cases hv : v = c <;> by_cases hx : x = c <;> simp [hv, hx] <;> omega
      | succ i =>
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
          have h := ih i (by simp at hi; omega)
          omega

def swap (xs : List Color) (i j : Nat) : List Color :=
  match xs[i]?, xs[j]? with
  | some vi, some vj => (xs.set i vj).set j vi
  | _, _ => xs

theorem swap_length (xs : List Color) (i j : Nat) :
    (swap xs i j).length = xs.length := by
  unfold swap
  cases hi : xs[i]? with
  | none => rfl
  | some vi =>
      cases hj : xs[j]? with
      | none => rfl
      | some vj => simp

theorem swap_getElem?_i (xs : List Color) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (swap xs i j)[i]? = xs[j]? := by
  unfold swap
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  by_cases hij : i = j
  · subst hij
    rw [getElem?_set_eq _ _ _ (by simp; exact hi)]
  · rw [getElem?_set_ne _ j i _ (Ne.symm hij)]
    rw [getElem?_set_eq _ _ _ hi]

theorem swap_getElem?_j (xs : List Color) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    (swap xs i j)[j]? = xs[i]? := by
  unfold swap
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  rw [getElem?_set_eq _ _ _ (by simp; exact hj)]

theorem swap_getElem?_other (xs : List Color) (i j k : Nat)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swap xs i j)[k]? = xs[k]? := by
  unfold swap
  cases hi : xs[i]? with
  | none => rfl
  | some vi =>
      cases hj : xs[j]? with
      | none => rfl
      | some vj =>
          rw [getElem?_set_ne _ j k _ (Ne.symm hkj)]
          rw [getElem?_set_ne _ i k _ (Ne.symm hki)]

theorem swap_count (xs : List Color) (i j : Nat) (c : Color) :
    (swap xs i j).count c = xs.count c := by
  unfold swap
  cases hi : xs[i]? with
  | none => rfl
  | some vi =>
      cases hj : xs[j]? with
      | none => rfl
      | some vj =>
          have hilen : i < xs.length := lt_length_of_getElem?_eq_some hi
          have hjlen : j < xs.length := lt_length_of_getElem?_eq_some hj
          have hvi : xs[i] = vi := by
            rw [List.getElem?_eq_getElem hilen] at hi
            exact Option.some.inj hi
          have hvj : xs[j] = vj := by
            rw [List.getElem?_eq_getElem hjlen] at hj
            exact Option.some.inj hj
          have hjlen' : j < (xs.set i vj).length := by simp; exact hjlen
          have h1 := count_set_add xs i vj c hilen
          have h2 := count_set_add (xs.set i vj) j vi c hjlen'
          have hsetj : (xs.set i vj)[j]'hjlen' = vj := by
            by_cases hij : i = j
            · subst hij
              have hget := getElem?_set_eq xs i vj hilen
              rw [List.getElem?_eq_getElem hjlen'] at hget
              exact Option.some.inj hget
            · have hget := getElem?_set_ne xs i j vj hij
              rw [List.getElem?_eq_getElem hjlen',
                  List.getElem?_eq_getElem hjlen] at hget
              rw [Option.some.inj hget, hvj]
          rw [hvi] at h1
          rw [hsetj] at h2
          simp only
          omega

/-! ## Dijkstra's 3-Way Partition Algorithm -/

structure DNFState where
  arr : List Color
  lo  : Nat
  mid : Nat
  hi  : Nat
  deriving Repr

def DNFState.init (xs : List Color) : DNFState :=
  { arr := xs, lo := 0, mid := 0, hi := xs.length }

def dnfStep (st : DNFState) : DNFState :=
  match st.arr[st.mid]? with
  | some .red =>
      { arr := swap st.arr st.lo st.mid
        lo  := st.lo + 1
        mid := st.mid + 1
        hi  := st.hi }
  | some .white =>
      { arr := st.arr
        lo  := st.lo
        mid := st.mid + 1
        hi  := st.hi }
  | some .blue =>
      let hi' := st.hi - 1
      { arr := swap st.arr st.mid hi'
        lo  := st.lo
        mid := st.mid
        hi  := hi' }
  | none => st

theorem dnfStep_measure_lt (st : DNFState)
    (h1 : st.mid < st.hi) (h2 : st.mid < st.arr.length) :
    (dnfStep st).hi - (dnfStep st).mid < st.hi - st.mid := by
  unfold dnfStep
  rw [List.getElem?_eq_getElem h2]
  cases st.arr[st.mid] <;> simp <;> omega

theorem dnfStep_measure_eq (st : DNFState)
    (h1 : st.mid < st.hi) (h2 : st.mid < st.arr.length) :
    (dnfStep st).hi - (dnfStep st).mid = st.hi - st.mid - 1 := by
  unfold dnfStep
  rw [List.getElem?_eq_getElem h2]
  cases st.arr[st.mid] <;> simp <;> omega

def dnfLoop (st : DNFState) : DNFState :=
  if _h : st.mid < st.hi ∧ st.mid < st.arr.length then
    dnfLoop (dnfStep st)
  else
    st
termination_by st.hi - st.mid
decreasing_by
  exact dnfStep_measure_lt st _h.1 _h.2

def dnfSteps (st : DNFState) : Nat :=
  if _h : st.mid < st.hi ∧ st.mid < st.arr.length then
    1 + dnfSteps (dnfStep st)
  else
    0
termination_by st.hi - st.mid
decreasing_by
  exact dnfStep_measure_lt st _h.1 _h.2

def dnfPartition (xs : List Color) : List Color :=
  (dnfLoop (DNFState.init xs)).arr

/-! ## Loop Invariant & Preservation -/

structure DNFInv (orig : List Color) (st : DNFState) : Prop where
  len_eq : st.arr.length = orig.length
  bounds : st.lo ≤ st.mid ∧ st.mid ≤ st.hi ∧ st.hi ≤ st.arr.length
  reds   : ∀ k, k < st.lo → st.arr[k]? = some .red
  whites : ∀ k, st.lo ≤ k → k < st.mid → st.arr[k]? = some .white
  blues  : ∀ k, st.hi ≤ k → k < st.arr.length → st.arr[k]? = some .blue
  perm   : Perm st.arr orig

theorem dnfInv_init (xs : List Color) : DNFInv xs (DNFState.init xs) where
  len_eq := rfl
  bounds := ⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_refl _⟩
  reds   := by intro k hk; simp [DNFState.init] at hk
  whites := by intro k h1 h2; simp [DNFState.init] at h1 h2
  blues  := by intro k h1 h2; simp [DNFState.init] at h1 h2; omega
  perm   := by intro c; rfl

theorem dnfInv_step (orig : List Color) (st : DNFState)
    (hinv : DNFInv orig st) (hmid : st.mid < st.hi) :
    DNFInv orig (dnfStep st) := by
  have hlo_mid := hinv.bounds.1
  have hhi_len := hinv.bounds.2.2
  have hmid_len : st.mid < st.arr.length := Nat.lt_of_lt_of_le hmid hhi_len
  have hlo_len : st.lo < st.arr.length := Nat.lt_of_le_of_lt hlo_mid hmid_len
  unfold dnfStep
  rw [List.getElem?_eq_getElem hmid_len]
  cases hcol : st.arr[st.mid] with
  | red =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [swap_length, hinv.len_eq]
      · simp only [swap_length]; omega
      · intro k hk
        simp only at hk
        by_cases hklo : k < st.lo
        · rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
          exact hinv.reds k hklo
        · have hkeq : k = st.lo := by omega
          subst hkeq
          rw [swap_getElem?_i _ _ _ hlo_len hmid_len]
          rw [List.getElem?_eq_getElem hmid_len, hcol]
      · intro k hk1 hk2
        simp only at hk1 hk2
        by_cases hkmid : k < st.mid
        · rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
          exact hinv.whites k (by omega) hkmid
        · have hkeq : k = st.mid := by omega
          subst hkeq
          rw [swap_getElem?_j _ _ _ hlo_len hmid_len]
          exact hinv.whites st.lo (Nat.le_refl _) (by omega)
      · intro k hk1 hk2
        simp only [swap_length] at hk1 hk2
        rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
        exact hinv.blues k hk1 hk2
      · intro c
        simp only
        rw [swap_count]
        exact hinv.perm c
  | white =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hinv.len_eq
      · simp only; omega
      · intro k hk
        exact hinv.reds k hk
      · intro k hk1 hk2
        simp only at hk1 hk2
        by_cases hkmid : k < st.mid
        · exact hinv.whites k hk1 hkmid
        · have hkeq : k = st.mid := by omega
          subst hkeq
          rw [List.getElem?_eq_getElem hmid_len, hcol]
      · intro k hk1 hk2
        exact hinv.blues k hk1 hk2
      · exact hinv.perm
  | blue =>
      have hhi'_len : st.hi - 1 < st.arr.length := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [swap_length, hinv.len_eq]
      · simp only [swap_length]; omega
      · intro k hk
        simp only at hk
        rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
        exact hinv.reds k hk
      · intro k hk1 hk2
        simp only at hk1 hk2
        rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
        exact hinv.whites k hk1 hk2
      · intro k hk1 hk2
        simp only [swap_length] at hk1 hk2
        by_cases hkeq : k = st.hi - 1
        · subst hkeq
          rw [swap_getElem?_j _ _ _ hmid_len hhi'_len]
          rw [List.getElem?_eq_getElem hmid_len, hcol]
        · rw [swap_getElem?_other _ _ _ _ (by omega) (by omega)]
          exact hinv.blues k (by omega) hk2
      · intro c
        simp only
        rw [swap_count]
        exact hinv.perm c

theorem dnfLoop_inv_and_done (orig : List Color) (st : DNFState) (hinv : DNFInv orig st) :
    DNFInv orig (dnfLoop st) ∧ (dnfLoop st).mid = (dnfLoop st).hi := by
  by_cases h : st.mid < st.hi ∧ st.mid < st.arr.length
  · unfold dnfLoop
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact dnfLoop_inv_and_done orig (dnfStep st) (dnfInv_step orig st hinv h.1)
  · unfold dnfLoop
    rw [dite_eq_right_of_eq_false (eq_false h)]
    refine ⟨hinv, ?_⟩
    have hmid_hi := hinv.bounds.2.1
    have hhi_len := hinv.bounds.2.2
    omega
termination_by st.hi - st.mid
decreasing_by
  exact dnfStep_measure_lt st h.1 h.2

/-! ## Exact Step Complexity (Termination in `n` Steps) -/

theorem dnfSteps_eq_diff (st : DNFState) (hbound : st.hi ≤ st.arr.length) :
    dnfSteps st = st.hi - st.mid := by
  by_cases h : st.mid < st.hi ∧ st.mid < st.arr.length
  · unfold dnfSteps
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hbound' : (dnfStep st).hi ≤ (dnfStep st).arr.length := by
      unfold dnfStep
      rw [List.getElem?_eq_getElem h.2]
      cases st.arr[st.mid] <;> simp [swap_length] <;> omega
    have ih := dnfSteps_eq_diff (dnfStep st) hbound'
    have hmeas := dnfStep_measure_eq st h.1 h.2
    omega
  · unfold dnfSteps
    rw [dite_eq_right_of_eq_false (eq_false h)]
    omega
termination_by st.hi - st.mid
decreasing_by
  exact dnfStep_measure_lt st h.1 h.2

theorem dnfSteps_init (xs : List Color) :
    dnfSteps (DNFState.init xs) = xs.length := by
  have h := dnfSteps_eq_diff (DNFState.init xs) (Nat.le_refl _)
  simpa [DNFState.init] using h

/-! ## Sortedness and Partitioning of the Output -/

theorem sorted_of_pairwise_getElem? (xs : List Color)
    (h : ∀ (i j : Nat) (a b : Color), i < j → xs[i]? = some a → xs[j]? = some b → a ≤ b) :
    Sorted xs := by
  induction xs with
  | nil => exact Sorted.nil
  | cons x xs ih =>
      cases xs with
      | nil => exact Sorted.singleton x
      | cons y ys =>
          have hxy : x ≤ y := h 0 1 x y (by omega) rfl rfl
          have htail : Sorted (y :: ys) := by
            apply ih
            intro i j a b hij ha hb
            exact h (i + 1) (j + 1) a b (by omega) ha hb
          exact Sorted.cons hxy htail

theorem dnfPartition_partitioned (xs : List Color) :
    ∃ lo hi,
      lo ≤ hi ∧ hi ≤ (dnfPartition xs).length ∧
      (∀ k, k < lo → (dnfPartition xs)[k]? = some .red) ∧
      (∀ k, lo ≤ k → k < hi → (dnfPartition xs)[k]? = some .white) ∧
      (∀ k, hi ≤ k → k < (dnfPartition xs).length → (dnfPartition xs)[k]? = some .blue) := by
  have ⟨hinv, hdone⟩ := dnfLoop_inv_and_done xs (DNFState.init xs) (dnfInv_init xs)
  refine ⟨(dnfLoop (DNFState.init xs)).lo, (dnfLoop (DNFState.init xs)).hi, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hinv.bounds.1; omega
  · exact hinv.bounds.2.2
  · exact hinv.reds
  · intro k hk1 hk2
    exact hinv.whites k hk1 (by omega)
  · exact hinv.blues

theorem dnfPartition_sorted (xs : List Color) :
    Sorted (dnfPartition xs) := by
  obtain ⟨lo, hi, hlo_hi, hhi_len, hreds, hwhites, hblues⟩ := dnfPartition_partitioned xs
  apply sorted_of_pairwise_getElem?
  intro i j a b hij ha hb
  have hj_len : j < (dnfPartition xs).length := lt_length_of_getElem?_eq_some hb
  by_cases hi_red : i < lo
  · have ha' := hreds i hi_red
    rw [ha'] at ha
    have ha_eq : a = .red := Option.some.inj ha.symm
    subst ha_eq
    cases b with
    | red   => exact color_le_refl _
    | white => exact red_le_white
    | blue  => exact red_le_blue
  · by_cases hi_white : i < hi
    · have ha' := hwhites i (by omega) hi_white
      rw [ha'] at ha
      have ha_eq : a = .white := Option.some.inj ha.symm
      subst ha_eq
      by_cases hj_white : j < hi
      · have hb' := hwhites j (by omega) hj_white
        rw [hb'] at hb
        have hb_eq : b = .white := Option.some.inj hb.symm
        subst hb_eq
        exact color_le_refl _
      · have hb' := hblues j (by omega) hj_len
        rw [hb'] at hb
        have hb_eq : b = .blue := Option.some.inj hb.symm
        subst hb_eq
        exact white_le_blue
    · have ha' := hblues i (by omega) (by omega)
      have hb' := hblues j (by omega) hj_len
      rw [ha'] at ha; rw [hb'] at hb
      have ha_eq : a = .blue := Option.some.inj ha.symm
      have hb_eq : b = .blue := Option.some.inj hb.symm
      subst ha_eq; subst hb_eq
      exact color_le_refl _

theorem dnfPartition_perm (xs : List Color) :
    Perm (dnfPartition xs) xs :=
  (dnfLoop_inv_and_done xs (DNFState.init xs) (dnfInv_init xs)).1.perm

theorem dnfPartition_correct (xs : List Color) :
    Sorted (dnfPartition xs) ∧
    Perm (dnfPartition xs) xs ∧
    dnfSteps (DNFState.init xs) = xs.length :=
  ⟨dnfPartition_sorted xs, dnfPartition_perm xs, dnfSteps_init xs⟩

end Algorithms.DutchNationalFlag

#print axioms Algorithms.DutchNationalFlag.dnfInv_step
#print axioms Algorithms.DutchNationalFlag.dnfSteps_init
#print axioms Algorithms.DutchNationalFlag.dnfPartition_partitioned
#print axioms Algorithms.DutchNationalFlag.dnfPartition_sorted
#print axioms Algorithms.DutchNationalFlag.dnfPartition_perm
#print axioms Algorithms.DutchNationalFlag.dnfPartition_correct
