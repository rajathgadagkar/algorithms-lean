namespace Algorithms.SlidingWindowMonotonicDeque

/-!
# Sliding Window Maximum via Monotonic Deque

Formalization of the linear-time sliding window maximum algorithm using a
monotonic decreasing index deque (Gil–Werman 1993; Lemire 2006).

Given a sequence `a : Nat → Nat` and window size `k ≥ 1`, at each index `i`
the window covers `[winLo k i, i]` where `winLo k i = i + 1 - k`. The algorithm
maintains a deque `dq : List Nat` (front-to-back) by:
1. Popping expired indices `< winLo k i` from the front (`popFrontExpired`);
2. Popping indices `j` with `a j ≤ a i` from the back (`popBackLE`);
3. Pushing `i` onto the back.

We prove:
1. Full deque invariant (`DequeInv`): nonempty, all indices within the window,
   strictly increasing indices, strictly decreasing values, and dominance over
   all discarded indices in the window.
2. Exact window maximum at the deque front (`runDeque_front_eq_windowMax`).
3. Linear total push/pop operation bound: `totalOps + dq.length = 2 * n`,
   hence `totalOps ≤ 2 * n` (`runDeque_ops_le_two_n`).
-/

/-! ## Window Maximum Specification -/

def winLo (k i : Nat) : Nat :=
  i + 1 - k

def rangeMax (a : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0     => a lo
  | d + 1 => max (rangeMax a lo d) (a (lo + d + 1))

def windowMax (a : Nat → Nat) (k i : Nat) : Nat :=
  rangeMax a (winLo k i) (i - winLo k i)

theorem rangeMax_ge (a : Nat → Nat) (lo d : Nat) :
    ∀ j, lo ≤ j → j ≤ lo + d → a j ≤ rangeMax a lo d := by
  induction d with
  | zero =>
      intro j h1 h2
      have hjeq : j = lo := by omega
      subst hjeq
      exact Nat.le_refl _
  | succ d ih =>
      intro j h1 h2
      simp only [rangeMax]
      by_cases hjd : j ≤ lo + d
      · exact Nat.le_trans (ih j h1 hjd) (Nat.le_max_left _ _)
      · have hjeq : j = lo + d + 1 := by omega
        subst hjeq
        exact Nat.le_max_right _ _

theorem rangeMax_mem (a : Nat → Nat) (lo d : Nat) :
    ∃ j, lo ≤ j ∧ j ≤ lo + d ∧ rangeMax a lo d = a j := by
  induction d with
  | zero =>
      exact ⟨lo, Nat.le_refl _, by omega, rfl⟩
  | succ d ih =>
      obtain ⟨j, hj1, hj2, hjeq⟩ := ih
      simp only [rangeMax]
      by_cases hle : rangeMax a lo d ≤ a (lo + d + 1)
      · refine ⟨lo + d + 1, by omega, by omega, ?_⟩
        exact Nat.max_eq_right hle
      · refine ⟨j, hj1, by omega, ?_⟩
        rw [Nat.max_eq_left (Nat.le_of_not_le hle), hjeq]

theorem eq_windowMax_of_mem_of_max (a : Nat → Nat) (k i m : Nat)
    (hm_lo : winLo k i ≤ m) (hm_hi : m ≤ i)
    (hdom : ∀ j, winLo k i ≤ j → j ≤ i → a j ≤ a m) :
    a m = windowMax a k i := by
  unfold windowMax
  have hlo_le : winLo k i ≤ i := by omega
  have h1 : a m ≤ rangeMax a (winLo k i) (i - winLo k i) :=
    rangeMax_ge a (winLo k i) (i - winLo k i) m hm_lo (by omega)
  obtain ⟨j, hj1, hj2, hjeq⟩ := rangeMax_mem a (winLo k i) (i - winLo k i)
  have h2 : rangeMax a (winLo k i) (i - winLo k i) ≤ a m := by
    rw [hjeq]
    exact hdom j hj1 (by omega)
  exact Nat.le_antisymm h1 h2

/-! ## Monotonicity Predicates -/

inductive StrictlyInc : List Nat → Prop where
  | nil : StrictlyInc []
  | singleton (x : Nat) : StrictlyInc [x]
  | cons {x y : Nat} {xs : List Nat} (hxy : x < y) (h : StrictlyInc (y :: xs)) :
      StrictlyInc (x :: y :: xs)

inductive StrictlyDec (a : Nat → Nat) : List Nat → Prop where
  | nil : StrictlyDec a []
  | singleton (x : Nat) : StrictlyDec a [x]
  | cons {x y : Nat} {xs : List Nat} (hxy : a y < a x) (h : StrictlyDec a (y :: xs)) :
      StrictlyDec a (x :: y :: xs)

theorem strictlyInc_tail {x : Nat} {xs : List Nat} (h : StrictlyInc (x :: xs)) :
    StrictlyInc xs := by
  cases h with
  | singleton => exact StrictlyInc.nil
  | cons _ htail => exact htail

theorem strictlyDec_tail {a : Nat → Nat} {x : Nat} {xs : List Nat}
    (h : StrictlyDec a (x :: xs)) : StrictlyDec a xs := by
  cases h with
  | singleton => exact StrictlyDec.nil
  | cons _ htail => exact htail

theorem strictlyInc_append_right {xs ys : List Nat} (h : StrictlyInc (xs ++ ys)) :
    StrictlyInc ys := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih => exact ih (strictlyInc_tail h)

theorem strictlyInc_append_left {xs ys : List Nat} (h : StrictlyInc (xs ++ ys)) :
    StrictlyInc xs := by
  induction xs with
  | nil => exact StrictlyInc.nil
  | cons x xs ih =>
      cases xs with
      | nil => exact StrictlyInc.singleton x
      | cons y ys' =>
          cases h with
          | cons hxy htail =>
              exact StrictlyInc.cons hxy (ih htail)

theorem strictlyDec_append_right {a : Nat → Nat} {xs ys : List Nat}
    (h : StrictlyDec a (xs ++ ys)) : StrictlyDec a ys := by
  induction xs with
  | nil => simpa using h
  | cons x xs ih => exact ih (strictlyDec_tail h)

theorem strictlyDec_append_left {a : Nat → Nat} {xs ys : List Nat}
    (h : StrictlyDec a (xs ++ ys)) : StrictlyDec a xs := by
  induction xs with
  | nil => exact StrictlyDec.nil
  | cons x xs ih =>
      cases xs with
      | nil => exact StrictlyDec.singleton x
      | cons y ys' =>
          cases h with
          | cons hxy htail =>
              exact StrictlyDec.cons hxy (ih htail)

theorem strictlyInc_append_singleton {xs : List Nat} {z : Nat}
    (h : StrictlyInc xs) (hlt : ∀ x ∈ xs, x < z) :
    StrictlyInc (xs ++ [z]) := by
  induction xs with
  | nil => exact StrictlyInc.singleton z
  | cons x xs ih =>
      cases xs with
      | nil =>
          exact StrictlyInc.cons (hlt x List.mem_cons_self) (StrictlyInc.singleton z)
      | cons y ys =>
          cases h with
          | cons hxy htail =>
              exact StrictlyInc.cons hxy
                (ih htail (fun u hu => hlt u (List.mem_cons_of_mem x hu)))

theorem strictlyDec_append_singleton_of_last {a : Nat → Nat} {pref : List Nat} {b z : Nat}
    (h : StrictlyDec a (pref ++ [b])) (hbz : a z < a b) :
    StrictlyDec a ((pref ++ [b]) ++ [z]) := by
  induction pref with
  | nil =>
      exact StrictlyDec.cons hbz (StrictlyDec.singleton z)
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases h with
          | cons hxb _ =>
              exact StrictlyDec.cons hxb (StrictlyDec.cons hbz (StrictlyDec.singleton z))
      | cons y ys =>
          cases h with
          | cons hxy htail =>
              exact StrictlyDec.cons hxy (ih htail)

theorem strictlyDec_head_ge_mem {a : Nat → Nat} {f : Nat} {rest : List Nat}
    (h : StrictlyDec a (f :: rest)) :
    ∀ d ∈ f :: rest, a d ≤ a f := by
  induction rest generalizing f with
  | nil =>
      intro d hd
      cases hd with
      | head => exact Nat.le_refl _
      | tail _ hmem => cases hmem
  | cons y ys ih =>
      cases h with
      | cons hfy htail =>
          intro d hd
          cases hd with
          | head => exact Nat.le_refl _
          | tail _ hmem =>
              have hle : a d ≤ a y := ih htail d hmem
              omega

/-! ## Monotonic Deque Operations & Op Counter -/

/-- Pop all expired indices `< lo` from the front of the deque, returning
    `(remainingDeque, popCount)`. -/
def popFrontExpired (lo : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | j :: rest =>
      if j < lo then
        let res := popFrontExpired lo rest
        (res.1, res.2 + 1)
      else
        (j :: rest, 0)

/-- Pop from the head of a reversed deque all indices `j` with `a j ≤ v`,
    returning `(remainingReversedDeque, popCount)`. -/
def popBackRev (a : Nat → Nat) (v : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | j :: rest =>
      if a j ≤ v then
        let res := popBackRev a v rest
        (res.1, res.2 + 1)
      else
        (j :: rest, 0)

/-- Pop from the back of a front-to-back deque all indices `j` with `a j ≤ v`,
    returning `(remainingDeque, popCount)`. -/
def popBackLE (a : Nat → Nat) (v : Nat) (dq : List Nat) : List Nat × Nat :=
  let res := popBackRev a v dq.reverse
  (res.1.reverse, res.2)

structure DequeState where
  dq       : List Nat
  totalOps : Nat
  deriving Repr

def DequeState.init : DequeState :=
  { dq := [], totalOps := 0 }

/-- Process index `i` in the sliding window of size `k`:
    1. Pop expired indices `< winLo k i` from the front.
    2. Pop indices with value `≤ a i` from the back.
    3. Push `i` at the back (1 push operation). -/
def stepDeque (a : Nat → Nat) (k i : Nat) (st : DequeState) : DequeState :=
  let r1 := popFrontExpired (winLo k i) st.dq
  let r2 := popBackLE a (a i) r1.1
  { dq       := r2.1 ++ [i]
    totalOps := st.totalOps + r1.2 + r2.2 + 1 }

/-- Run the monotonic deque over the first `n` elements `0, 1, ..., n - 1`. -/
def runDeque (a : Nat → Nat) (k : Nat) : Nat → DequeState
  | 0     => DequeState.init
  | n + 1 => stepDeque a k n (runDeque a k n)

/-! ## Helper Specifications for `popFrontExpired` and `popBackLE` -/

theorem popFrontExpired_spec (lo : Nat) (dq : List Nat) :
    ∃ expired,
      dq = expired ++ (popFrontExpired lo dq).1 ∧
      expired.length = (popFrontExpired lo dq).2 ∧
      (∀ j ∈ expired, j < lo) ∧
      ((popFrontExpired lo dq).1 = [] ∨
        ∃ f rest, (popFrontExpired lo dq).1 = f :: rest ∧ lo ≤ f) := by
  induction dq with
  | nil =>
      refine ⟨[], rfl, rfl, (fun _ h => nomatch h), Or.inl rfl⟩
  | cons j rest ih =>
      simp only [popFrontExpired]
      split
      · next hlt =>
          obtain ⟨exp, hEq, hLen, hAll, hFront⟩ := ih
          refine ⟨j :: exp, ?_, ?_, ?_, hFront⟩
          · simp only [List.cons_append]
            exact congrArg (List.cons j) hEq
          · simp only [List.length_cons, hLen]
          · intro u hu
            cases hu with
            | head => exact hlt
            | tail _ hmem => exact hAll u hmem
      · next hge =>
          refine ⟨[], rfl, rfl, (fun _ h => nomatch h), Or.inr ⟨j, rest, rfl, by omega⟩⟩

theorem popBackRev_spec (a : Nat → Nat) (v : Nat) (r : List Nat) :
    ∃ dropped,
      r = dropped ++ (popBackRev a v r).1 ∧
      dropped.length = (popBackRev a v r).2 ∧
      (∀ j ∈ dropped, a j ≤ v) ∧
      ((popBackRev a v r).1 = [] ∨
        ∃ b rest, (popBackRev a v r).1 = b :: rest ∧ v < a b) := by
  induction r with
  | nil =>
      refine ⟨[], rfl, rfl, (fun _ h => nomatch h), Or.inl rfl⟩
  | cons j rest ih =>
      simp only [popBackRev]
      split
      · next hle =>
          obtain ⟨drp, hEq, hLen, hAll, hHead⟩ := ih
          refine ⟨j :: drp, ?_, ?_, ?_, hHead⟩
          · simp only [List.cons_append]
            exact congrArg (List.cons j) hEq
          · simp only [List.length_cons, hLen]
          · intro u hu
            cases hu with
            | head => exact hle
            | tail _ hmem => exact hAll u hmem
      · next hgt =>
          refine ⟨[], rfl, rfl, (fun _ h => nomatch h), Or.inr ⟨j, rest, rfl, by omega⟩⟩

theorem popBackLE_spec (a : Nat → Nat) (v : Nat) (dq : List Nat) :
    ∃ dropped,
      dq = (popBackLE a v dq).1 ++ dropped ∧
      dropped.length = (popBackLE a v dq).2 ∧
      (∀ j ∈ dropped, a j ≤ v) ∧
      ((popBackLE a v dq).1 = [] ∨
        ∃ pref b, (popBackLE a v dq).1 = pref ++ [b] ∧ v < a b) := by
  obtain ⟨drp, hEq, hLen, hAll, hHead⟩ := popBackRev_spec a v dq.reverse
  refine ⟨drp.reverse, ?_, ?_, ?_, ?_⟩
  · unfold popBackLE
    have hrev := congrArg List.reverse hEq
    simpa [List.reverse_reverse, List.reverse_append] using hrev
  · simp [popBackLE, hLen]
  · intro j hj
    exact hAll j (List.mem_reverse.mp hj)
  · unfold popBackLE
    rcases hHead with hnil | ⟨b, rest, hcons, hgt⟩
    · left; simp [hnil]
    · right
      refine ⟨rest.reverse, b, ?_, hgt⟩
      simp [hcons]

/-! ## Deque Invariant & Preservation -/

structure DequeInv (a : Nat → Nat) (k i : Nat) (dq : List Nat) : Prop where
  nonempty  : dq ≠ []
  in_window : ∀ j ∈ dq, winLo k i ≤ j ∧ j ≤ i
  idx_inc   : StrictlyInc dq
  val_dec   : StrictlyDec a dq
  dominates : ∀ j, winLo k i ≤ j → j ≤ i → ∃ d ∈ dq, j ≤ d ∧ a j ≤ a d

theorem dequeInv_step_zero (a : Nat → Nat) (k : Nat) (hk : 1 ≤ k) :
    DequeInv a k 0 (stepDeque a k 0 DequeState.init).dq := by
  have hdq : (stepDeque a k 0 DequeState.init).dq = [0] := by
    simp [stepDeque, DequeState.init, popFrontExpired, popBackLE, popBackRev]
  rw [hdq]
  refine ⟨by simp, ?_, StrictlyInc.singleton 0, StrictlyDec.singleton 0, ?_⟩
  · intro j hj
    cases hj with
    | head => simp [winLo]; omega
    | tail _ h => cases h
  · intro j hj1 hj2
    have hjeq : j = 0 := by omega
    subst hjeq
    exact ⟨0, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩

theorem dequeInv_step_succ (a : Nat → Nat) (k i : Nat) (hk : 1 ≤ k) (st : DequeState)
    (hinv : DequeInv a k i st.dq) :
    DequeInv a k (i + 1) (stepDeque a k (i + 1) st).dq := by
  unfold stepDeque
  dsimp only
  let lo' := winLo k (i + 1)
  obtain ⟨exp, hEq1, _, hExpLt, hFront1⟩ := popFrontExpired_spec lo' st.dq
  let dq1 := (popFrontExpired lo' st.dq).1
  obtain ⟨drp, hEq2, _, hDrpLE, hBack2⟩ := popBackLE_spec a (a (i + 1)) dq1
  let dq2 := (popBackLE a (a (i + 1)) dq1).1
  have hdq2_sub_dq1 : ∀ u ∈ dq2, u ∈ dq1 := by
    intro u hu; rw [hEq2]; exact List.mem_append_left drp hu
  have hdq1_sub_dq : ∀ u ∈ dq1, u ∈ st.dq := by
    intro u hu; rw [hEq1]; exact List.mem_append_right exp hu
  have hdq1_inc : StrictlyInc dq1 := by
    have h := hinv.idx_inc; rw [hEq1] at h; exact strictlyInc_append_right h
  have hdq2_inc : StrictlyInc dq2 := by
    have h := hdq1_inc; rw [hEq2] at h; exact strictlyInc_append_left h
  have hdq1_dec : StrictlyDec a dq1 := by
    have h := hinv.val_dec; rw [hEq1] at h; exact strictlyDec_append_right h
  have hdq2_dec : StrictlyDec a dq2 := by
    have h := hdq1_dec; rw [hEq2] at h; exact strictlyDec_append_left h
  have hlo_mono : winLo k i ≤ lo' := by simp [lo', winLo]; omega
  have hlo'_le : lo' ≤ i + 1 := by simp [lo', winLo]; omega
  have hdq1_ge_lo' : ∀ u ∈ dq1, lo' ≤ u := by
    rcases hFront1 with hnil | ⟨f, rest, hcons, hfle⟩
    · intro u hu
      dsimp only [dq1] at hu
      rw [hnil] at hu
      cases hu
    · intro u hu
      dsimp only [dq1] at hu hdq1_inc
      rw [hcons] at hu hdq1_inc
      cases hu with
      | head => exact hfle
      | tail _ hmem =>
          have hlt : f < u := by
            clear hcons hfle hEq1 hEq2 hExpLt hDrpLE hBack2 hdq2_sub_dq1 hdq1_sub_dq hdq2_inc hdq1_dec hdq2_dec
            induction rest generalizing f with
            | nil => cases hmem
            | cons y ys ih =>
                cases hdq1_inc with
                | cons hfy htail =>
                    cases hmem with
                    | head => exact hfy
                    | tail _ hm => exact Nat.lt_trans hfy (ih y htail hm)
          omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro j hj
    rcases List.mem_append.mp hj with hj2 | hji
    · have hj1 : j ∈ dq1 := hdq2_sub_dq1 j hj2
      have hjdq : j ∈ st.dq := hdq1_sub_dq j hj1
      have hhi := (hinv.in_window j hjdq).2
      exact ⟨hdq1_ge_lo' j hj1, by omega⟩
    · cases hji with
      | head => exact ⟨hlo'_le, Nat.le_refl _⟩
      | tail _ h => cases h
  · apply strictlyInc_append_singleton hdq2_inc
    intro u hu
    have hudq : u ∈ st.dq := hdq1_sub_dq u (hdq2_sub_dq1 u hu)
    have hle := (hinv.in_window u hudq).2
    omega
  · rcases hBack2 with hnil | ⟨pref, b, heq, hgt⟩
    · rw [hnil]; exact StrictlyDec.singleton (i + 1)
    · dsimp only [dq2] at hdq2_dec
      rw [heq] at hdq2_dec ⊢
      exact strictlyDec_append_singleton_of_last hdq2_dec hgt
  · intro j hj1 hj2
    by_cases hjeq : j = i + 1
    · subst hjeq
      exact ⟨i + 1, List.mem_append_right dq2 List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
    · have hji : j ≤ i := by omega
      obtain ⟨d, hd_dq, hjd, hajd⟩ := hinv.dominates j (Nat.le_trans hlo_mono hj1) hji
      rw [hEq1] at hd_dq
      have hd_dq1 : d ∈ dq1 := by
        rcases List.mem_append.mp hd_dq with hd_exp | hd_1
        · have hlt := hExpLt d hd_exp
          omega
        · exact hd_1
      rw [hEq2] at hd_dq1
      rcases List.mem_append.mp hd_dq1 with hd_2 | hd_drp
      · exact ⟨d, List.mem_append_left [i + 1] hd_2, hjd, hajd⟩
      · have hd_le := hDrpLE d hd_drp
        exact ⟨i + 1, List.mem_append_right dq2 List.mem_cons_self, by omega,
               Nat.le_trans hajd hd_le⟩

theorem runDeque_inv (a : Nat → Nat) (k n : Nat) (hk : 1 ≤ k) :
    DequeInv a k n (runDeque a k (n + 1)).dq := by
  induction n with
  | zero => exact dequeInv_step_zero a k hk
  | succ n ih => exact dequeInv_step_succ a k n hk (runDeque a k (n + 1)) ih

/-! ## Exact Window Maximum at Deque Front -/

theorem runDeque_front_eq_windowMax (a : Nat → Nat) (k i : Nat) (hk : 1 ≤ k) :
    ∃ m rest,
      (runDeque a k (i + 1)).dq = m :: rest ∧
      a m = windowMax a k i := by
  have hinv := runDeque_inv a k i hk
  cases hdq : (runDeque a k (i + 1)).dq with
  | nil => exact absurd hdq hinv.nonempty
  | cons m rest =>
      refine ⟨m, rest, rfl, ?_⟩
      have hm_win := hinv.in_window m (by rw [hdq]; exact List.mem_cons_self)
      have hdec := hinv.val_dec
      rw [hdq] at hdec
      apply eq_windowMax_of_mem_of_max a k i m hm_win.1 hm_win.2
      intro j hj1 hj2
      obtain ⟨d, hd_mem, _, hajd⟩ := hinv.dominates j hj1 hj2
      rw [hdq] at hd_mem
      exact Nat.le_trans hajd (strictlyDec_head_ge_mem hdec d hd_mem)

/-! ## Linear Amortized Total Operation Bound (`≤ 2 * n`) -/

theorem stepDeque_ops_potential (a : Nat → Nat) (k i : Nat) (st : DequeState) :
    (stepDeque a k i st).totalOps + (stepDeque a k i st).dq.length =
    st.totalOps + st.dq.length + 2 := by
  unfold stepDeque
  dsimp only
  obtain ⟨exp, hEq1, hLen1, _, _⟩ := popFrontExpired_spec (winLo k i) st.dq
  obtain ⟨drp, hEq2, hLen2, _, _⟩ :=
    popBackLE_spec a (a i) (popFrontExpired (winLo k i) st.dq).1
  have hlen_dq : st.dq.length = exp.length + (popFrontExpired (winLo k i) st.dq).1.length := by
    conv => lhs; rw [hEq1]
    rw [List.length_append]
  have hlen_dq1 :
      (popFrontExpired (winLo k i) st.dq).1.length =
      (popBackLE a (a i) (popFrontExpired (winLo k i) st.dq).1).1.length + drp.length := by
    conv => lhs; rw [hEq2]
    rw [List.length_append]
  simp only [List.length_append, List.length_singleton]
  omega

theorem runDeque_ops_potential (a : Nat → Nat) (k n : Nat) :
    (runDeque a k n).totalOps + (runDeque a k n).dq.length = 2 * n := by
  induction n with
  | zero => simp [runDeque, DequeState.init]
  | succ n ih =>
      simp only [runDeque]
      have h := stepDeque_ops_potential a k n (runDeque a k n)
      omega

theorem runDeque_ops_le_two_n (a : Nat → Nat) (k n : Nat) :
    (runDeque a k n).totalOps ≤ 2 * n := by
  have h := runDeque_ops_potential a k n
  omega

end Algorithms.SlidingWindowMonotonicDeque

#print axioms Algorithms.SlidingWindowMonotonicDeque.dequeInv_step_succ
#print axioms Algorithms.SlidingWindowMonotonicDeque.runDeque_inv
#print axioms Algorithms.SlidingWindowMonotonicDeque.runDeque_front_eq_windowMax
#print axioms Algorithms.SlidingWindowMonotonicDeque.runDeque_ops_potential
#print axioms Algorithms.SlidingWindowMonotonicDeque.runDeque_ops_le_two_n
