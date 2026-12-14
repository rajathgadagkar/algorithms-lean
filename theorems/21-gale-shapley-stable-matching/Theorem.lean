/-
  Theorem 21: Gale–Shapley Stable Matching — Termination, Perfection, Stability & Proposer-Optimality
  (Gale–Shapley 1962)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.GaleShapley

/-- A stable matching instance with `n` proposers and `n` receivers (`Fin n`).
    Each proposer `p` has a bijective preference list `propPref p` (rank 0 is most preferred)
    with inverse `propRank p`. Each receiver `w` has a strict total ranking `recvRank w`. -/
structure Instance (n : Nat) where
  propPref : Fin n → Fin n → Fin n
  propRank : Fin n → Fin n → Fin n
  propPref_rank : ∀ p w, propPref p (propRank p w) = w
  propRank_pref : ∀ p r, propRank p (propPref p r) = r
  recvRank : Fin n → Fin n → Fin n
  recvRank_inj : ∀ w p₁ p₂, recvRank w p₁ = recvRank w p₂ → p₁ = p₂

/-- Proposer `p` strictly prefers receiver `w₁` over `w₂`. -/
def pPrefers {n : Nat} (inst : Instance n) (p w₁ w₂ : Fin n) : Prop :=
  (inst.propRank p w₁).val < (inst.propRank p w₂).val

/-- Receiver `w` strictly prefers proposer `p₁` over `p₂`. -/
def rPrefers {n : Nat} (inst : Instance n) (w p₁ p₂ : Fin n) : Prop :=
  (inst.recvRank w p₁).val < (inst.recvRank w p₂).val

/-- A matching `M : Fin n → Fin n` (proposer ↦ receiver) is perfect iff it is a bijection. -/
def IsPerfectMatching {n : Nat} (M : Fin n → Fin n) : Prop :=
  (∀ p₁ p₂, M p₁ = M p₂ → p₁ = p₂) ∧ (∀ w, ∃ p, M p = w)

/-- Pair `(p, w)` blocks matching `M` if `p` prefers `w` to `M p` and `w` prefers `p`
    to `w`'s partner under `M`. -/
def Blocks {n : Nat} (inst : Instance n) (M : Fin n → Fin n) (p w : Fin n) : Prop :=
  pPrefers inst p w (M p) ∧ ∃ p', M p' = w ∧ rPrefers inst w p p'

/-- A matching `M` is stable iff it is perfect and admits no blocking pair. -/
def IsStable {n : Nat} (inst : Instance n) (M : Fin n → Fin n) : Prop :=
  IsPerfectMatching M ∧ ∀ p w, ¬ Blocks inst M p w

/-! ### Finite Pigeonhole Principle on `Fin n` -/

/-- Helper: every injective function `f : Fin n → Fin n` is surjective. -/
theorem fin_surj_of_inj : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ i j, f i = f j → i = j) → ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro n
  induction n with
  | zero =>
    intro _ _ y
    exact Fin.elim0 y
  | succ k ih =>
    intro f hinj y
    -- Consider `f (Fin.last k)`
    by_cases hlast : f ⟨k, Nat.lt_succ_self k⟩ = y
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · -- Swap `y` and `f (last k)` in the codomain so the restriction to `Fin k` lands in `Fin k`
      let z := f ⟨k, Nat.lt_succ_self k⟩
      let swap (v : Fin (k + 1)) : Fin (k + 1) :=
        if v = z then ⟨k, Nat.lt_succ_self k⟩
        else if v = ⟨k, Nat.lt_succ_self k⟩ then z
        else v
      have swap_inj : ∀ a b, swap a = swap b → a = b := by
        intro a b hab
        have hinv : ∀ x, swap (swap x) = x := by
          intro x
          simp only [swap]
          by_cases hxz : x = z
          · subst hxz
            simp only [↓reduceIte]
            by_cases hzk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = z
            · rw [hzk]; simp
            · simp [hzk]
          · by_cases hxk : x = ⟨k, Nat.lt_succ_self k⟩
            · subst hxk; simp [hxz]
            · simp [hxz, hxk]
        have := congrArg swap hab
        rw [hinv, hinv] at this
        exact this
      have hlt_k : ∀ i : Fin k, (swap (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val < k := by
        intro i
        have hne_last : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        have hne_z : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ z :=
          fun heq => hne_last (hinj _ _ heq)
        have hswap_ne : swap (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro heq
          have hsz : swap z = ⟨k, Nat.lt_succ_self k⟩ := by simp [swap]
          exact hne_z (swap_inj _ _ (heq.trans hsz.symm))
        have hle := (swap (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
        exact Classical.byContradiction fun hge =>
          hswap_ne (Fin.ext (show (swap (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val = k by omega))
      let g : Fin k → Fin k := fun i =>
        ⟨(swap (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val, hlt_k i⟩
      have g_inj : ∀ i j, g i = g j → i = j := by
        intro i j hij
        have hval_eq := congrArg Fin.val hij
        dsimp only [g] at hval_eq
        have hf := swap_inj _ _ (Fin.ext hval_eq)
        have hi := hinj _ _ hf
        have hival := congrArg Fin.val hi
        dsimp only at hival
        exact Fin.ext hival
      have hy_lt : (swap y).val < k := by
        have hsy_ne : swap y ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro heq
          have hsz : swap z = ⟨k, Nat.lt_succ_self k⟩ := by simp [swap]
          exact hlast (swap_inj _ _ (heq.trans hsz.symm)).symm
        have hle := (swap y).isLt
        exact Classical.byContradiction fun hge =>
          hsy_ne (Fin.ext (show (swap y).val = k by omega))
      rcases ih g g_inj ⟨(swap y).val, hy_lt⟩ with ⟨x, hx⟩
      have hsw_val := congrArg Fin.val hx
      dsimp only [g] at hsw_val
      exact ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, swap_inj _ _ (Fin.ext hsw_val)⟩

/-! ### Gale–Shapley Deferred-Acceptance Algorithm -/

/-- Execution state of the Gale–Shapley algorithm. -/
structure State (n : Nat) where
  nextIdx : Fin n → Nat
  engaged : Fin n → Option (Fin n)
  propMatch : Fin n → Option (Fin n)

/-- Initial state: no proposals made, all proposers and receivers free. -/
def initState (n : Nat) : State n where
  nextIdx := fun _ => 0
  engaged := fun _ => none
  propMatch := fun _ => none

/-- Helper: update a function at a single point. -/
def update {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) : Fin n → α :=
  fun x => if x = k then v else f x

/-- Find an unmatched proposer who has not yet exhausted their preference list. -/
def findFree {n : Nat} (st : State n) : Option (Fin n) :=
  (List.finRange n).find? (fun p => st.propMatch p == none && decide (st.nextIdx p < n))

/-- Single proposal step by proposer `p` with `st.nextIdx p < n`. -/
def proposeStep {n : Nat} (inst : Instance n) (st : State n) (p : Fin n)
    (hr : st.nextIdx p < n) : State n :=
  let w := inst.propPref p ⟨st.nextIdx p, hr⟩
  let nextIdx' := update st.nextIdx p (st.nextIdx p + 1)
  match st.engaged w with
  | none =>
    { nextIdx := nextIdx'
      engaged := update st.engaged w (some p)
      propMatch := update st.propMatch p (some w) }
  | some p' =>
    if (inst.recvRank w p).val < (inst.recvRank w p').val then
      { nextIdx := nextIdx'
        engaged := update st.engaged w (some p)
        propMatch := update (update st.propMatch p' none) p (some w) }
    else
      { nextIdx := nextIdx'
        engaged := st.engaged
        propMatch := st.propMatch }

/-- Run Gale–Shapley for at most `fuel` proposal steps, returning `(finalState, stepsUsed)`. -/
def runGS {n : Nat} (inst : Instance n) : Nat → State n → State n × Nat
  | 0, st => (st, 0)
  | fuel + 1, st =>
    match findFree st with
    | none => (st, 0)
    | some p =>
      if hr : st.nextIdx p < n then
        let (stFinal, steps) := runGS inst fuel (proposeStep inst st p hr)
        (stFinal, steps + 1)
      else
        (st, 0)

/-- Full Gale–Shapley execution with fuel `n * n`. -/
def galeShapleyState {n : Nat} (inst : Instance n) : State n × Nat :=
  runGS inst (n * n) (initState n)

/-- Total number of proposals made across all proposers in state `st`. -/
def totalProposals {n : Nat} (st : State n) : Nat :=
  ((List.finRange n).map st.nextIdx).sum

/-! ### Core Invariants of Gale–Shapley -/

/-- The five-part Gale–Shapley loop invariant:
    1. `bound`: every proposer has made at most `n` proposals.
    2. `cons`: `propMatch` and `engaged` are exact inverses.
    3. `proposed`: any currently matched proposer has already proposed to their partner.
    4. `rejected`: every receiver a proposer has proposed to and is not currently matched
       with is engaged to someone that receiver strictly prefers.
    5. `noValidRejected`: no proposer is ever rejected by a valid stable partner. -/
structure Inv {n : Nat} (inst : Instance n) (st : State n) : Prop where
  bound : ∀ p, st.nextIdx p ≤ n
  cons : ∀ p w, st.propMatch p = some w ↔ st.engaged w = some p
  proposed : ∀ p w, st.propMatch p = some w → (inst.propRank p w).val < st.nextIdx p
  rejected : ∀ p (r : Nat) (hr : r < st.nextIdx p),
    st.propMatch p ≠ some (inst.propPref p ⟨r, Nat.lt_of_lt_of_le hr (bound p)⟩) →
    ∃ p', st.engaged (inst.propPref p ⟨r, Nat.lt_of_lt_of_le hr (bound p)⟩) = some p' ∧
      rPrefers inst (inst.propPref p ⟨r, Nat.lt_of_lt_of_le hr (bound p)⟩) p' p
  noValidRejected : ∀ p (r : Nat) (hr : r < st.nextIdx p),
    st.propMatch p ≠ some (inst.propPref p ⟨r, Nat.lt_of_lt_of_le hr (bound p)⟩) →
    ∀ M, IsStable inst M → M p ≠ inst.propPref p ⟨r, Nat.lt_of_lt_of_le hr (bound p)⟩

theorem inv_init {n : Nat} (inst : Instance n) : Inv inst (initState n) where
  bound := fun _ => Nat.zero_le n
  cons := fun _ _ => by simp [initState]
  proposed := fun _ _ h => by simp [initState] at h
  rejected := fun _ _ hr => by simp [initState] at hr
  noValidRejected := fun _ _ hr => by simp [initState] at hr

/-! ### Sum / Potential Lemmas for Termination -/

private theorem sum_map_le_mul {n : Nat} (f : Fin n → Nat) (hf : ∀ i, f i ≤ n) :
    ((List.finRange n).map f).sum ≤ n * n := by
  have h1 : ∀ l : List (Fin n), (l.map f).sum ≤ l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hf a
      omega
  have h2 := h1 (List.finRange n)
  rw [List.length_finRange] at h2
  exact h2

private theorem sum_map_update_succ {n : Nat} (f : Fin n → Nat) (p : Fin n) :
    ((List.finRange n).map (update f p (f p + 1))).sum = ((List.finRange n).map f).sum + 1 := by
  have hgen : ∀ l : List (Fin n), l.Nodup → p ∈ l →
      (l.map (update f p (f p + 1))).sum = (l.map f).sum + 1 := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hmem
      simp only [List.map_cons, List.sum_cons]
      rcases hmem with rfl | htl
      · have hrest : rest.map (update f p (f p + 1)) = rest.map f := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ p := fun h => hnd.1 (h ▸ hx)
          simp [update, hne]
        rw [hrest]
        simp only [update, ↓reduceIte]
        omega
      · have hne : a ≠ p := fun h => hnd.1 (h ▸ htl)
        rw [ih hnd.2 htl]
        simp only [update, hne, ↓reduceIte]
        omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange p)

private theorem totalProposals_proposeStep {n : Nat} (inst : Instance n) (st : State n)
    (p : Fin n) (hr : st.nextIdx p < n) :
    totalProposals (proposeStep inst st p hr) = totalProposals st + 1 := by
  dsimp only [totalProposals, proposeStep]
  cases st.engaged (inst.propPref p ⟨st.nextIdx p, hr⟩) with
  | none => exact sum_map_update_succ st.nextIdx p
  | some p' =>
    dsimp only
    split <;> exact sum_map_update_succ st.nextIdx p

private theorem sum_map_le_length_mul {n : Nat} (f : Fin n → Nat) (hf : ∀ i, f i ≤ n)
    (l : List (Fin n)) : (l.map f).sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := hf a
    omega

private theorem totalProposals_lt_of_lt {n : Nat} (st : State n)
    (hbound : ∀ i, st.nextIdx i ≤ n) (p : Fin n) (hp : st.nextIdx p < n) :
    totalProposals st < n * n := by
  have hgen : ∀ l : List (Fin n), p ∈ l → (l.map st.nextIdx).sum < l.length * n := by
    intro l hmem
    induction l with
    | nil => cases hmem
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · have hrest := sum_map_le_length_mul st.nextIdx hbound rest
        omega
      · have := ih htl
        have := hbound a
        omega
  have h := hgen (List.finRange n) (List.mem_finRange p)
  rw [List.length_finRange] at h
  exact h

/-! ### Preservation of `Inv` under `proposeStep` -/

private theorem findFree_some {n : Nat} {st : State n} {p : Fin n}
    (hf : findFree st = some p) :
    st.propMatch p = none ∧ st.nextIdx p < n := by
  unfold findFree at hf
  have hpred := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact hpred

private theorem findFree_none {n : Nat} {st : State n}
    (hf : findFree st = none) :
    ∀ p : Fin n, st.propMatch p = none → ¬ st.nextIdx p < n := by
  intro p hpm hlt
  unfold findFree at hf
  have h := List.find?_eq_none.mp hf p (List.mem_finRange p)
  simp [hpm, hlt] at h

/-- Key helper for proposer-optimality: if `w` prefers `p_win` over `p_lose`, and `p_win`
    has not been rejected by any valid partner strictly preferred to `w`, then no stable
    matching can pair `p_lose` with `w`. -/
private theorem no_stable_match_when_rejected {n : Nat} (inst : Instance n)
    (w p_win p_lose : Fin n)
    (hne : p_win ≠ p_lose)
    (hpref_w : rPrefers inst w p_win p_lose)
    (hwin_all_before : ∀ w' : Fin n, pPrefers inst p_win w' w →
      ∀ M, IsStable inst M → M p_win ≠ w') :
    ∀ M, IsStable inst M → M p_lose ≠ w := by
  intro M hM hMl
  let w' := M p_win
  have hw'_ne : w' ≠ w := by
    intro heq
    exact hne (hM.1.1 p_win p_lose (heq.trans hMl.symm))
  have hrank_ne : (inst.propRank p_win (M p_win)).val ≠ (inst.propRank p_win w).val := by
    intro heq
    have hfin : inst.propRank p_win (M p_win) = inst.propRank p_win w := Fin.ext heq
    have := congrArg (inst.propPref p_win) hfin
    rw [inst.propPref_rank, inst.propPref_rank] at this
    exact hw'_ne this
  by_cases hlt : (inst.propRank p_win (M p_win)).val < (inst.propRank p_win w).val
  · exact hwin_all_before (M p_win) hlt M hM rfl
  · have hpref_p : pPrefers inst p_win w (M p_win) := by
      unfold pPrefers
      omega
    exact hM.2 p_win w ⟨hpref_p, p_lose, hMl, hpref_w⟩

/-- `proposeStep` preserves all five invariants of `Inv`. -/
theorem inv_proposeStep {n : Nat} (inst : Instance n) (st : State n) (hinv : Inv inst st)
    (p : Fin n) (hfree : st.propMatch p = none) (hr : st.nextIdx p < n) :
    Inv inst (proposeStep inst st p hr) := by
  dsimp only [proposeStep]
  generalize hw_def : inst.propPref p ⟨st.nextIdx p, hr⟩ = w
  have hrank_w : (inst.propRank p w).val = st.nextIdx p := by
    rw [← hw_def, inst.propRank_pref]
  have hbound' : ∀ q, update st.nextIdx p (st.nextIdx p + 1) q ≤ n := by
    intro q
    simp only [update]
    split
    · omega
    · exact hinv.bound q
  -- Helper: any receiver ranked strictly before `w` by `p` has already rejected `p`
  have hp_before : ∀ w' : Fin n, pPrefers inst p w' w →
      ∀ M, IsStable inst M → M p ≠ w' := by
    intro w' hlt M hM
    have hr' : (inst.propRank p w').val < st.nextIdx p := by
      unfold pPrefers at hlt; omega
    have hpref_eq : inst.propPref p ⟨(inst.propRank p w').val,
        Nat.lt_of_lt_of_le hr' (hinv.bound p)⟩ = w' :=
      inst.propPref_rank p w'
    have h := hinv.noValidRejected p (inst.propRank p w').val hr'
    rw [hpref_eq] at h
    exact h (by rw [hfree]; simp) M hM
  cases heng : st.engaged w with
  | none =>
    dsimp only
    refine ⟨hbound', ?_, ?_, ?_, ?_⟩
    · -- cons
      intro q v
      simp only [update]
      by_cases hqp : q = p <;> by_cases hvw : v = w
      · subst hqp; subst hvw; simp
      · subst hqp; simp only [↓reduceIte, hvw, Option.some.injEq]
        constructor
        · intro h; exact absurd h.symm hvw
        · intro h
          have := (hinv.cons q v).mpr h
          rw [hfree] at this; cases this
      · subst hvw; simp only [hqp, ↓reduceIte, Option.some.injEq]
        constructor
        · intro h
          have := (hinv.cons q v).mp h
          rw [heng] at this; cases this
        · intro h; exact absurd h.symm hqp
      · simp only [hqp, hvw, ↓reduceIte]
        exact hinv.cons q v
    · -- proposed
      intro q v hqm
      simp only [update] at hqm ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, Option.some.injEq] at hqm ⊢
        subst hqm
        omega
      · simp only [hqp, ↓reduceIte] at hqm ⊢
        exact hinv.proposed q v hqm
    · -- rejected
      intro q r hr' hne
      simp only [update] at hr' hne ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte] at hr' hne
        have hr_lt : r < st.nextIdx q :=
          Classical.byContradiction fun hge => by
            have hreq : r = st.nextIdx q := by omega
            apply hne
            congr 1
            exact ((congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def).symm
        have ⟨p', hp', hpref⟩ := hinv.rejected q r hr_lt (by rw [hfree]; simp)
        have hvw : inst.propPref q ⟨r, by omega⟩ ≠ w := by
          intro heq
          rw [heq, heng] at hp'; cases hp'
        simp only [hvw, ↓reduceIte]
        exact ⟨p', hp', hpref⟩
      · simp only [hqp, ↓reduceIte] at hr' hne
        have ⟨p', hp', hpref⟩ := hinv.rejected q r hr' hne
        have hvw : inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (hinv.bound q)⟩ ≠ w := by
          intro heq
          rw [heq, heng] at hp'; cases hp'
        simp only [hvw, ↓reduceIte]
        exact ⟨p', hp', hpref⟩
    · -- noValidRejected
      intro q r hr' hne M hM
      simp only [update] at hr' hne
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte] at hr' hne
        have hr_lt : r < st.nextIdx q :=
          Classical.byContradiction fun hge => by
            have hreq : r = st.nextIdx q := by omega
            apply hne
            congr 1
            exact ((congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def).symm
        exact hinv.noValidRejected q r hr_lt (by rw [hfree]; simp) M hM
      · simp only [hqp, ↓reduceIte] at hr' hne
        exact hinv.noValidRejected q r hr' hne M hM
  | some p' =>
    dsimp only
    have hp'_match : st.propMatch p' = some w := (hinv.cons p' w).mpr heng
    have hne_pp' : p ≠ p' := by
      intro heq; subst heq; rw [hfree] at hp'_match; cases hp'_match
    by_cases hpref : (inst.recvRank w p).val < (inst.recvRank w p').val
    · -- w accepts p and dumps p'
      simp only [hpref, ↓reduceIte]
      refine ⟨hbound', ?_, ?_, ?_, ?_⟩
      · -- cons
        intro q v
        simp only [update]
        by_cases hqp : q = p <;> by_cases hvw : v = w
        · subst hqp; subst hvw; simp
        · subst hqp; simp only [↓reduceIte, hvw, Option.some.injEq]
          constructor
          · intro h; exact absurd h.symm hvw
          · intro h
            have := (hinv.cons q v).mpr h
            rw [hfree] at this; cases this
        · subst hvw; simp only [hqp, ↓reduceIte]
          by_cases hqp' : q = p'
          · subst hqp'; simp [hne_pp']
          · simp only [hqp', ↓reduceIte, Option.some.injEq]
            constructor
            · intro h
              have := (hinv.cons q v).mp h
              rw [heng] at this
              exact absurd (Option.some.inj this).symm hqp'
            · intro h; exact absurd h.symm hqp
        · simp only [hqp, hvw, ↓reduceIte]
          by_cases hqp' : q = p'
          · subst hqp'
            simp only [↓reduceIte]
            constructor
            · intro h; cases h
            · intro h
              have := (hinv.cons q v).mpr h
              rw [hp'_match] at this
              exact absurd (Option.some.inj this).symm hvw
          · simp only [hqp', ↓reduceIte]
            exact hinv.cons q v
      · -- proposed
        intro q v hqm
        simp only [update] at hqm ⊢
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, Option.some.injEq] at hqm ⊢
          subst hqm; omega
        · simp only [hqp, ↓reduceIte] at hqm ⊢
          by_cases hqp' : q = p'
          · subst hqp'; simp at hqm
          · simp only [hqp', ↓reduceIte] at hqm
            exact hinv.proposed q v hqm
      · -- rejected
        intro q r hr' hne
        simp only [update] at hr' hne ⊢
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte] at hr' hne
          have hr_lt : r < st.nextIdx q :=
            Classical.byContradiction fun hge => by
              have hreq : r = st.nextIdx q := by omega
              apply hne
              congr 1
              exact ((congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def).symm
          have ⟨p'', hp'', hpref''⟩ := hinv.rejected q r hr_lt (by rw [hfree]; simp)
          by_cases hvw : inst.propPref q ⟨r, by omega⟩ = w
          · exfalso
            have h1 := congrArg (inst.propRank q) hvw
            rw [inst.propRank_pref] at h1
            have h2 := congrArg Fin.val h1
            dsimp at h2; omega
          · simp only [hvw, ↓reduceIte]
            exact ⟨p'', hp'', hpref''⟩
        · simp only [hqp, ↓reduceIte] at hr' hne
          by_cases hvw : inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (hinv.bound q)⟩ = w
          · simp only [hvw, ↓reduceIte]
            by_cases hqp' : q = p'
            · subst hqp'
              exact ⟨p, rfl, hpref⟩
            · have hne_old : st.propMatch q ≠ some w := by
                intro h
                have := (hinv.cons q w).mp h
                rw [heng] at this
                exact hqp' (Option.some.inj this).symm
              have ⟨p'', hp'', hpref''⟩ := hinv.rejected q r hr' (by rw [hvw]; exact hne_old)
              rw [hvw, heng] at hp''
              cases hp''
              rw [hvw] at hpref''
              exact ⟨p, rfl, Nat.lt_trans hpref hpref''⟩
          · simp only [hvw, ↓reduceIte]
            by_cases hqp' : q = p'
            · subst hqp'
              have hne_old : st.propMatch q ≠
                  some (inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (hinv.bound q)⟩) := by
                rw [hp'_match]
                intro h; exact hvw (Option.some.inj h).symm
              exact hinv.rejected q r hr' hne_old
            · simp only [hqp', ↓reduceIte] at hne
              exact hinv.rejected q r hr' hne
      · -- noValidRejected
        intro q r hr' hne M hM
        simp only [update] at hr' hne
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte] at hr' hne
          have hr_lt : r < st.nextIdx q :=
            Classical.byContradiction fun hge => by
              have hreq : r = st.nextIdx q := by omega
              apply hne
              congr 1
              exact ((congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def).symm
          exact hinv.noValidRejected q r hr_lt (by rw [hfree]; simp) M hM
        · simp only [hqp, ↓reduceIte] at hr' hne
          by_cases hqp' : q = p'
          · subst hqp'
            by_cases hvw : inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (hinv.bound q)⟩ = w
            · rw [hvw]
              exact no_stable_match_when_rejected inst w p q hne_pp' hpref hp_before M hM
            · have hne_old : st.propMatch q ≠
                  some (inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (hinv.bound q)⟩) := by
                rw [hp'_match]
                intro h; exact hvw (Option.some.inj h).symm
              exact hinv.noValidRejected q r hr' hne_old M hM
          · simp only [hqp', ↓reduceIte] at hne
            exact hinv.noValidRejected q r hr' hne M hM
    · -- w rejects p (keeps p')
      simp only [hpref, ↓reduceIte]
      have hpref' : rPrefers inst w p' p := by
        unfold rPrefers
        have hne_rk : (inst.recvRank w p).val ≠ (inst.recvRank w p').val := by
          intro heq
          exact hne_pp' (inst.recvRank_inj w p p' (Fin.ext heq))
        omega
      have hp'_before : ∀ w' : Fin n, pPrefers inst p' w' w →
          ∀ M, IsStable inst M → M p' ≠ w' := by
        intro w' hlt M hM
        have hr_w' : (inst.propRank p' w').val < st.nextIdx p' :=
          Nat.lt_trans hlt (hinv.proposed p' w hp'_match)
        have hpref_eq : inst.propPref p' ⟨(inst.propRank p' w').val,
            Nat.lt_of_lt_of_le hr_w' (hinv.bound p')⟩ = w' :=
          inst.propPref_rank p' w'
        have hw'_ne : w' ≠ w := by
          intro heq; subst heq; unfold pPrefers at hlt; omega
        have h := hinv.noValidRejected p' (inst.propRank p' w').val hr_w'
        rw [hpref_eq] at h
        exact h (by rw [hp'_match]; intro heq; exact hw'_ne (Option.some.inj heq).symm) M hM
      refine ⟨hbound', hinv.cons, ?_, ?_, ?_⟩
      · -- proposed
        intro q v hqm
        simp only [update]
        by_cases hqp : q = p
        · subst hqp; rw [hfree] at hqm; cases hqm
        · simp only [hqp, ↓reduceIte]
          exact hinv.proposed q v hqm
      · -- rejected
        intro q r hr' hne
        simp only [update] at hr'
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte] at hr'
          by_cases hlt : r < st.nextIdx q
          · exact hinv.rejected q r hlt hne
          · have hreq : r = st.nextIdx q := by omega
            have hw_eq : inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (by omega)⟩ = w :=
              (congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def
            rw [hw_eq]
            exact ⟨p', heng, hpref'⟩
        · simp only [hqp, ↓reduceIte] at hr'
          exact hinv.rejected q r hr' hne
      · -- noValidRejected
        intro q r hr' hne M hM
        simp only [update] at hr'
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte] at hr'
          by_cases hlt : r < st.nextIdx q
          · exact hinv.noValidRejected q r hlt hne M hM
          · have hreq : r = st.nextIdx q := by omega
            have hw_eq : inst.propPref q ⟨r, Nat.lt_of_lt_of_le hr' (by omega)⟩ = w :=
              (congrArg (inst.propPref q) (Fin.ext hreq)).trans hw_def
            rw [hw_eq]
            exact no_stable_match_when_rejected inst w p' q hne_pp'.symm hpref' hp'_before M hM
        · simp only [hqp, ↓reduceIte] at hr'
          exact hinv.noValidRejected q r hr' hne M hM

/-! ### Part 1: Termination in at most `n²` Proposals -/

private theorem runGS_spec {n : Nat} (inst : Instance n) (fuel : Nat) (st : State n)
    (hinv : Inv inst st) (hfuel : n * n - totalProposals st ≤ fuel) :
    let res := runGS inst fuel st
    Inv inst res.1 ∧ findFree res.1 = none ∧ res.2 ≤ fuel ∧
    totalProposals res.1 = totalProposals st + res.2 := by
  induction fuel generalizing st with
  | zero =>
    have htot_le : totalProposals st ≤ n * n := sum_map_le_mul st.nextIdx hinv.bound
    have htot_eq : totalProposals st = n * n := by omega
    have hnone : findFree st = none := by
      cases hf : findFree st with
      | none => rfl
      | some p =>
        have ⟨_, hlt⟩ := findFree_some hf
        have := totalProposals_lt_of_lt st hinv.bound p hlt
        omega
    simp only [runGS]
    exact ⟨hinv, hnone, Nat.le_refl 0, by omega⟩
  | succ fuel ih =>
    simp only [runGS]
    cases hf : findFree st with
    | none =>
      simp only
      exact ⟨hinv, hf, Nat.zero_le _, by omega⟩
    | some p =>
      have ⟨hfree, hr⟩ := findFree_some hf
      simp only [hr, ↓reduceDIte]
      have hinv' := inv_proposeStep inst st hinv p hfree hr
      have htot' := totalProposals_proposeStep inst st p hr
      have htot_lt := totalProposals_lt_of_lt st hinv.bound p hr
      have hfuel' : n * n - totalProposals (proposeStep inst st p hr) ≤ fuel := by omega
      have ⟨h1, h2, h3, h4⟩ := ih (proposeStep inst st p hr) hinv' hfuel'
      exact ⟨h1, h2, by omega, by omega⟩

/-- **Theorem 1 (Termination in at most `n²` proposals):**
    `galeShapleyState inst` terminates with `findFree = none`, preserves `Inv`,
    and performs at most `n * n` proposals. -/
theorem gs_terminates {n : Nat} (inst : Instance n) :
    Inv inst (galeShapleyState inst).1 ∧
    findFree (galeShapleyState inst).1 = none ∧
    (galeShapleyState inst).2 ≤ n * n := by
  have h0 : totalProposals (initState n) = 0 := by
    unfold totalProposals initState
    have hgen : ∀ l : List (Fin n), (l.map (fun _ : Fin n => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    exact hgen (List.finRange n)
  have ⟨h1, h2, h3, _⟩ := runGS_spec inst (n * n) (initState n) (inv_init inst) (by omega)
  exact ⟨h1, h2, h3⟩

/-! ### Part 2: Perfection (Every Proposer & Receiver Is Matched) -/

/-- At termination, every proposer is matched with some receiver. -/
theorem gs_all_proposers_matched {n : Nat} (inst : Instance n) :
    ∀ p : Fin n, ∃ w : Fin n, (galeShapleyState inst).1.propMatch p = some w := by
  have ⟨hinv, hnone, _⟩ := gs_terminates inst
  let st := (galeShapleyState inst).1
  intro p₀
  cases hpm : st.propMatch p₀ with
  | some w => exact ⟨w, rfl⟩
  | none =>
    exfalso
    have hge : ¬ st.nextIdx p₀ < n := findFree_none hnone p₀ hpm
    have heq_n : st.nextIdx p₀ = n := Nat.le_antisymm (hinv.bound p₀) (Nat.le_of_not_lt hge)
    -- Every receiver `w` was proposed to by `p₀` and is therefore engaged to some proposer
    have hall_eng : ∀ w : Fin n, ∃ p', st.engaged w = some p' := by
      intro w
      let r := (inst.propRank p₀ w).val
      have hr : r < st.nextIdx p₀ := by rw [heq_n]; exact (inst.propRank p₀ w).isLt
      have h := hinv.rejected p₀ r hr
      have hpref : inst.propPref p₀ ⟨r, Nat.lt_of_lt_of_le hr (hinv.bound p₀)⟩ = w :=
        inst.propPref_rank p₀ w
      rw [hpref] at h
      rcases h (by rw [hpm]; simp) with ⟨p', hp', _⟩
      exact ⟨p', hp'⟩
    -- Build the injective map `f : Fin n → Fin n` sending each receiver to their engaged proposer
    let f : Fin n → Fin n := fun w =>
      match st.engaged w with
      | some p' => p'
      | none => p₀
    have hf_spec : ∀ w, st.engaged w = some (f w) := by
      intro w
      rcases hall_eng w with ⟨p', hp'⟩
      dsimp only [f]
      rw [hp']
    have hf_inj : ∀ w₁ w₂, f w₁ = f w₂ → w₁ = w₂ := by
      intro w₁ w₂ heq
      have h1 := (hinv.cons (f w₁) w₁).mpr (hf_spec w₁)
      have h2 := (hinv.cons (f w₂) w₂).mpr (hf_spec w₂)
      rw [heq] at h1
      rw [h1] at h2
      exact Option.some.inj h2
    -- By finite pigeonhole, `f` is surjective, so `p₀ = f w` for some `w`
    rcases fin_surj_of_inj f hf_inj p₀ with ⟨w, hw⟩
    have h1 := (hinv.cons p₀ w).mpr (hw ▸ hf_spec w)
    rw [hpm] at h1
    cases h1

/-- Extract the total matching function `Fin n → Fin n` from the Gale–Shapley final state. -/
def galeShapley {n : Nat} (inst : Instance n) (p : Fin n) : Fin n :=
  match (galeShapleyState inst).1.propMatch p with
  | some w => w
  | none => p

theorem galeShapley_eq {n : Nat} (inst : Instance n) (p : Fin n) :
    (galeShapleyState inst).1.propMatch p = some (galeShapley inst p) := by
  rcases gs_all_proposers_matched inst p with ⟨w, hw⟩
  unfold galeShapley
  rw [hw]

/-- **Theorem 2 (Perfection):** `galeShapley inst` is a perfect matching (bijection `Fin n → Fin n`). -/
theorem gs_perfect {n : Nat} (inst : Instance n) :
    IsPerfectMatching (galeShapley inst) := by
  have ⟨hinv, _, _⟩ := gs_terminates inst
  have hinj : ∀ p₁ p₂, galeShapley inst p₁ = galeShapley inst p₂ → p₁ = p₂ := by
    intro p₁ p₂ heq
    have h1 := (hinv.cons p₁ (galeShapley inst p₁)).mp (galeShapley_eq inst p₁)
    have h2 := (hinv.cons p₂ (galeShapley inst p₂)).mp (galeShapley_eq inst p₂)
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  exact ⟨hinj, fin_surj_of_inj (galeShapley inst) hinj⟩

/-! ### Part 3: Stability (No Blocking Pair Exists) -/

/-- **Theorem 3 (Stability):** `galeShapley inst` is a stable matching. -/
theorem gs_stable {n : Nat} (inst : Instance n) :
    IsStable inst (galeShapley inst) := by
  have ⟨hinv, _, _⟩ := gs_terminates inst
  refine ⟨gs_perfect inst, ?_⟩
  intro p w ⟨hpref_p, p', hp'_match, hpref_w⟩
  have hpm := galeShapley_eq inst p
  have hr_w : (inst.propRank p w).val < (galeShapleyState inst).1.nextIdx p :=
    Nat.lt_trans hpref_p (hinv.proposed p (galeShapley inst p) hpm)
  have hw_ne : w ≠ galeShapley inst p := by
    intro heq; subst heq; unfold pPrefers at hpref_p; omega
  have hrej := hinv.rejected p (inst.propRank p w).val hr_w
  have hpref_eq : inst.propPref p ⟨(inst.propRank p w).val,
      Nat.lt_of_lt_of_le hr_w (hinv.bound p)⟩ = w :=
    inst.propPref_rank p w
  rw [hpref_eq] at hrej
  rcases hrej (by rw [hpm]; intro heq; exact hw_ne (Option.some.inj heq).symm) with ⟨p'', hp'', hpref_w'⟩
  have hp'_eng := (hinv.cons p' w).mp (hp'_match ▸ galeShapley_eq inst p')
  rw [hp'_eng] at hp''
  have heq_p : p' = p'' := Option.some.inj hp''
  subst heq_p
  unfold rPrefers at hpref_w hpref_w'
  omega

/-! ### Part 4: Proposer-Optimality -/

/-- **Theorem 4 (Proposer-Optimality):** For EVERY stable matching `M` and EVERY proposer `p`,
    `p` weakly prefers their Gale–Shapley partner `galeShapley inst p` to `M p`
    (i.e. `rank(galeShapley inst p) ≤ rank(M p)`). -/
theorem gs_proposer_optimal {n : Nat} (inst : Instance n) (M : Fin n → Fin n)
    (hM : IsStable inst M) (p : Fin n) :
    (inst.propRank p (galeShapley inst p)).val ≤ (inst.propRank p (M p)).val := by
  have ⟨hinv, _, _⟩ := gs_terminates inst
  exact Classical.byContradiction fun hgt => by
    have hlt : (inst.propRank p (M p)).val < (inst.propRank p (galeShapley inst p)).val := by omega
    have hpm := galeShapley_eq inst p
    have hr_m : (inst.propRank p (M p)).val < (galeShapleyState inst).1.nextIdx p :=
      Nat.lt_trans hlt (hinv.proposed p (galeShapley inst p) hpm)
    have hne : M p ≠ galeShapley inst p := by
      intro heq; rw [heq] at hlt; omega
    have hnv := hinv.noValidRejected p (inst.propRank p (M p)).val hr_m
    have hpref_eq : inst.propPref p ⟨(inst.propRank p (M p)).val,
        Nat.lt_of_lt_of_le hr_m (hinv.bound p)⟩ = M p :=
      inst.propPref_rank p (M p)
    rw [hpref_eq] at hnv
    exact hnv (by rw [hpm]; intro heq; exact hne (Option.some.inj heq).symm) M hM rfl

#print axioms gs_terminates
#print axioms gs_perfect
#print axioms gs_stable
#print axioms gs_proposer_optimal

end Algorithms.GaleShapley
