/-
  Theorem 47: Graham's List Scheduling: (2 - 1/m)-Approximation for Makespan
  (Graham 1966)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.GrahamListScheduling

/-- Sum of a list of natural numbers (total processing time of all jobs). -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Add a job of processing time `p` to machine `j` in load vector `L`. -/
def addJob {m : Nat} (L : Fin m → Nat) (j : Fin m) (p : Nat) : Fin m → Nat :=
  fun i => if i = j then L i + p else L i

/-- Maximum load across a list of machine indices. -/
def maxOver {m : Nat} (L : Fin m → Nat) : List (Fin m) → Nat
  | [] => 0
  | i :: rest => max (L i) (maxOver L rest)

/-- Makespan of a machine load vector `L : Fin m → Nat`. -/
def makespan {m : Nat} (L : Fin m → Nat) : Nat :=
  maxOver L (List.finRange m)

/-- Sum of loads over a list of machine indices. -/
def sumOver {m : Nat} (L : Fin m → Nat) : List (Fin m) → Nat
  | [] => 0
  | i :: rest => L i + sumOver L rest

/-- Total load across all `m` machines. -/
def totalLoad {m : Nat} (L : Fin m → Nat) : Nat :=
  sumOver L (List.finRange m)

/-- Find a machine of minimum load among a list of candidates, given a current best `best`. -/
def minMachineAux {m : Nat} (L : Fin m → Nat) (best : Fin m) : List (Fin m) → Fin m
  | [] => best
  | i :: rest =>
    if L i < L best then minMachineAux L i rest
    else minMachineAux L best rest

/-- A machine of minimum current load among `Fin m` (for `m > 0`). -/
def minMachine {m : Nat} (hm : 0 < m) (L : Fin m → Nat) : Fin m :=
  minMachineAux L ⟨0, hm⟩ (List.finRange m)

/-- Graham's greedy list scheduling starting from an initial load vector `L`:
    assign each job in order to a machine of minimum current load. -/
def listScheduleAux {m : Nat} (hm : 0 < m) (L : Fin m → Nat) : List Nat → (Fin m → Nat)
  | [] => L
  | p :: rest =>
    let j := minMachine hm L
    listScheduleAux hm (addJob L j p) rest

/-- Graham's List Scheduling algorithm starting from empty machines. -/
def listSchedule {m : Nat} (hm : 0 < m) (jobs : List Nat) : Fin m → Nat :=
  listScheduleAux hm (fun _ => 0) jobs

/-- Load vector induced by an arbitrary valid schedule `assign : Fin jobs.length → Fin m`
    mapping each job index to a machine. -/
def scheduleLoads {m : Nat} : (jobs : List Nat) → (Fin jobs.length → Fin m) → (Fin m → Nat)
  | [], _ => fun _ => 0
  | p :: rest, assign =>
    let restAssign : Fin rest.length → Fin m :=
      fun k => assign ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    addJob (scheduleLoads rest restAssign) (assign ⟨0, Nat.zero_lt_succ _⟩) p

/-! ### Helper Lemmas on `maxOver`, `makespan`, `sumOver`, `totalLoad` -/

private theorem le_maxOver {m : Nat} (L : Fin m → Nat) {xs : List (Fin m)} {i : Fin m}
    (hi : i ∈ xs) : L i ≤ maxOver L xs := by
  induction xs with
  | nil => cases hi
  | cons hd tl ih =>
    simp only [maxOver]
    simp only [List.mem_cons] at hi
    rcases hi with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem le_makespan {m : Nat} (L : Fin m → Nat) (i : Fin m) : L i ≤ makespan L :=
  le_maxOver L (List.mem_finRange i)

private theorem maxOver_mono {m : Nat} {L₁ L₂ : Fin m → Nat} (h : ∀ i, L₁ i ≤ L₂ i)
    (xs : List (Fin m)) : maxOver L₁ xs ≤ maxOver L₂ xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [maxOver]
    have hhd := h hd
    omega

theorem makespan_mono {m : Nat} {L₁ L₂ : Fin m → Nat} (h : ∀ i, L₁ i ≤ L₂ i) :
    makespan L₁ ≤ makespan L₂ :=
  maxOver_mono h (List.finRange m)

private theorem exists_eq_maxOver {m : Nat} (L : Fin m → Nat) {xs : List (Fin m)}
    (hne : xs ≠ []) : ∃ i ∈ xs, L i = maxOver L xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    cases tl with
    | nil =>
      refine ⟨hd, List.mem_cons_self, ?_⟩
      simp [maxOver]
    | cons hd2 tl2 =>
      have ⟨j, hjmem, hjeq⟩ := ih (by simp)
      change ∃ i ∈ hd :: hd2 :: tl2, L i = max (L hd) (maxOver L (hd2 :: tl2))
      by_cases hle : L hd ≤ maxOver L (hd2 :: tl2)
      · rw [Nat.max_eq_right hle]
        exact ⟨j, List.mem_cons_of_mem hd hjmem, hjeq⟩
      · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
        exact ⟨hd, List.mem_cons_self, rfl⟩

theorem exists_eq_makespan {m : Nat} (hm : 0 < m) (L : Fin m → Nat) :
    ∃ i : Fin m, L i = makespan L := by
  have hne : List.finRange m ≠ [] := by
    intro h
    have hmem : (⟨0, hm⟩ : Fin m) ∈ List.finRange m := List.mem_finRange _
    rw [h] at hmem
    cases hmem
  have ⟨i, _, hi⟩ := exists_eq_maxOver L hne
  exact ⟨i, hi⟩

private theorem sumOver_mono {m : Nat} {L₁ L₂ : Fin m → Nat} (h : ∀ i, L₁ i ≤ L₂ i)
    (xs : List (Fin m)) : sumOver L₁ xs ≤ sumOver L₂ xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [sumOver]
    exact Nat.add_le_add (h hd) ih

theorem totalLoad_mono {m : Nat} {L₁ L₂ : Fin m → Nat} (h : ∀ i, L₁ i ≤ L₂ i) :
    totalLoad L₁ ≤ totalLoad L₂ :=
  sumOver_mono h (List.finRange m)

private theorem sumOver_const {m : Nat} (c : Nat) (xs : List (Fin m)) :
    sumOver (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [sumOver]
  | cons hd tl ih =>
    simp only [sumOver, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem totalLoad_const {m : Nat} (c : Nat) :
    totalLoad (fun _ : Fin m => c) = m * c := by
  unfold totalLoad
  rw [sumOver_const, List.length_finRange]

theorem totalLoad_zero {m : Nat} : totalLoad (fun _ : Fin m => 0) = 0 := by
  rw [totalLoad_const, Nat.mul_zero]

private theorem sumOver_addJob_of_not_mem {m : Nat} (L : Fin m → Nat) (j : Fin m) (p : Nat)
    {xs : List (Fin m)} (hnot : j ∉ xs) :
    sumOver (addJob L j p) xs = sumOver L xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd ≠ j := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hnot_tl : j ∉ tl := fun hmem => hnot (List.mem_cons_of_mem hd hmem)
    simp only [sumOver, addJob, hne, ↓reduceIte]
    rw [ih hnot_tl]

private theorem sumOver_addJob_of_nodup {m : Nat} (L : Fin m → Nat) (j : Fin m) (p : Nat)
    {xs : List (Fin m)} (hnd : xs.Nodup) (hmem : j ∈ xs) :
    sumOver (addJob L j p) xs = sumOver L xs + p := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot_hd, hnd_tl⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · simp only [sumOver, addJob, ↓reduceIte]
      rw [sumOver_addJob_of_not_mem L j p hnot_hd]
      omega
    · have hne : hd ≠ j := fun heq => hnot_hd (heq ▸ htl)
      simp only [sumOver, addJob, hne, ↓reduceIte]
      rw [ih hnd_tl htl]
      omega

theorem totalLoad_addJob {m : Nat} (L : Fin m → Nat) (j : Fin m) (p : Nat) :
    totalLoad (addJob L j p) = totalLoad L + p :=
  sumOver_addJob_of_nodup L j p (List.nodup_finRange m) (List.mem_finRange j)

theorem le_addJob {m : Nat} (L : Fin m → Nat) (j : Fin m) (p : Nat) (i : Fin m) :
    L i ≤ addJob L j p i := by
  unfold addJob
  split <;> omega

private theorem minMachineAux_le {m : Nat} (L : Fin m → Nat) (best : Fin m) (xs : List (Fin m)) :
    L (minMachineAux L best xs) ≤ L best ∧
    ∀ i ∈ xs, L (minMachineAux L best xs) ≤ L i := by
  induction xs generalizing best with
  | nil =>
    exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons hd tl ih =>
    simp only [minMachineAux]
    by_cases hlt : L hd < L best
    · simp only [hlt, ↓reduceIte]
      have ⟨h1, h2⟩ := ih hd
      refine ⟨Nat.le_trans h1 (Nat.le_of_lt hlt), ?_⟩
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | htl
      · exact h1
      · exact h2 i htl
    · simp only [hlt, ↓reduceIte]
      have ⟨h1, h2⟩ := ih best
      refine ⟨h1, ?_⟩
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | htl
      · exact Nat.le_trans h1 (Nat.le_of_not_lt hlt)
      · exact h2 i htl

theorem minMachine_le {m : Nat} (hm : 0 < m) (L : Fin m → Nat) (i : Fin m) :
    L (minMachine hm L) ≤ L i :=
  (minMachineAux_le L ⟨0, hm⟩ (List.finRange m)).2 i (List.mem_finRange i)

/-! ### Part 1: Job Lower Bound (`∀ p ∈ jobs, p ≤ makespan opt`) -/

/-- **Job Lower Bound:** For any valid schedule `assign`, every job's processing time
    is at most the schedule's makespan. -/
theorem job_lower_bound {m : Nat} (jobs : List Nat) (assign : Fin jobs.length → Fin m) :
    ∀ p ∈ jobs, p ≤ makespan (scheduleLoads jobs assign) := by
  induction jobs with
  | nil =>
    intro p hp
    cases hp
  | cons hd tl ih =>
    intro p hp
    simp only [scheduleLoads]
    simp only [List.mem_cons] at hp
    rcases hp with rfl | htl
    · let j := assign ⟨0, Nat.zero_lt_succ _⟩
      have h1 : p ≤ addJob (scheduleLoads tl (fun k => assign ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) j p j := by
        simp [addJob]
      exact Nat.le_trans h1 (le_makespan _ j)
    · have hrest := ih (fun k => assign ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) p htl
      have hmono := makespan_mono (le_addJob (scheduleLoads tl (fun k => assign ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) (assign ⟨0, Nat.zero_lt_succ _⟩) hd)
      exact Nat.le_trans hrest hmono

/-! ### Part 2: Average-Load Lower Bound (`sumList jobs ≤ m * makespan opt`) -/

theorem scheduleLoads_totalLoad {m : Nat} (jobs : List Nat) (assign : Fin jobs.length → Fin m) :
    totalLoad (scheduleLoads jobs assign) = sumList jobs := by
  induction jobs with
  | nil =>
    simp [scheduleLoads, sumList, totalLoad_zero]
  | cons hd tl ih =>
    simp only [scheduleLoads, sumList]
    rw [totalLoad_addJob, ih]
    omega

theorem totalLoad_le_m_mul_makespan {m : Nat} (L : Fin m → Nat) :
    totalLoad L ≤ m * makespan L := by
  have h1 : totalLoad L ≤ totalLoad (fun _ : Fin m => makespan L) :=
    totalLoad_mono (fun i => le_makespan L i)
  rw [totalLoad_const] at h1
  exact h1

/-- **Average-Load Lower Bound:** For any valid schedule `assign`, the total processing
    time of all jobs is at most `m * makespan opt`. -/
theorem average_load_lower_bound {m : Nat} (jobs : List Nat) (assign : Fin jobs.length → Fin m) :
    sumList jobs ≤ m * makespan (scheduleLoads jobs assign) := by
  rw [← scheduleLoads_totalLoad jobs assign]
  exact totalLoad_le_m_mul_makespan (scheduleLoads jobs assign)

/-! ### Part 3: Graham's `(2 - 1/m)`-Approximation Theorem -/

/-- Key inductive invariant for Graham's List Scheduling:
    1. Total load equals the sum of all processed jobs.
    2. Every machine with nonzero load received some processed job `p` such that
       its load *before* receiving `p` (namely `L i - p`) is at most the load of every machine. -/
private def GrahamInv {m : Nat} (processed : List Nat) (L : Fin m → Nat) : Prop :=
  totalLoad L = sumList processed ∧
  ∀ i : Fin m, L i = 0 ∨ ∃ p ∈ processed, p ≤ L i ∧ ∀ k : Fin m, L i - p ≤ L k

private theorem grahamInv_init {m : Nat} :
    GrahamInv (m := m) [] (fun _ => 0) :=
  ⟨totalLoad_zero, fun _ => Or.inl rfl⟩

private theorem grahamInv_step {m : Nat} (hm : 0 < m) (processed : List Nat)
    (L : Fin m → Nat) (p : Nat) (hinv : GrahamInv processed L) :
    GrahamInv (p :: processed) (addJob L (minMachine hm L) p) := by
  rcases hinv with ⟨htot, hmach⟩
  let j := minMachine hm L
  constructor
  · rw [totalLoad_addJob, htot]
    simp only [sumList]
    omega
  · intro i
    by_cases hij : i = minMachine hm L
    · rw [hij]
      right
      refine ⟨p, List.mem_cons_self, ?_, ?_⟩
      · simp [addJob]
      · intro k
        have hsub : addJob L (minMachine hm L) p (minMachine hm L) - p = L (minMachine hm L) := by
          simp [addJob]
        rw [hsub]
        exact Nat.le_trans (minMachine_le hm L k) (le_addJob L (minMachine hm L) p k)
    · have heq : addJob L (minMachine hm L) p i = L i := by simp [addJob, hij]
      rw [heq]
      rcases hmach i with hzero | ⟨q, hqmem, hqle, hqall⟩
      · exact Or.inl hzero
      · right
        refine ⟨q, List.mem_cons_of_mem p hqmem, hqle, ?_⟩
        intro k
        exact Nat.le_trans (hqall k) (le_addJob L (minMachine hm L) p k)

private theorem listScheduleAux_inv {m : Nat} (hm : 0 < m)
    (processed remaining : List Nat) (L : Fin m → Nat)
    (hinv : GrahamInv processed L) :
    ∃ allJobs : List Nat,
      sumList allJobs = sumList processed + sumList remaining ∧
      (∀ p ∈ allJobs, p ∈ processed ∨ p ∈ remaining) ∧
      GrahamInv allJobs (listScheduleAux hm L remaining) := by
  induction remaining generalizing processed L with
  | nil =>
    refine ⟨processed, by simp [sumList], fun p hp => Or.inl hp, hinv⟩
  | cons p rest ih =>
    simp only [listScheduleAux]
    have hstep := grahamInv_step hm processed L p hinv
    have ⟨allJobs, hsum, hmem, hinv'⟩ := ih (p :: processed) (addJob L (minMachine hm L) p) hstep
    refine ⟨allJobs, ?_, ?_, hinv'⟩
    · simp only [sumList] at hsum ⊢
      omega
    · intro q hq
      rcases hmem q hq with hp' | hrest
      · simp only [List.mem_cons] at hp'
        rcases hp' with rfl | hproc
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hproc
      · exact Or.inr (List.mem_cons_of_mem p hrest)

/-- **Graham's `(2 - 1/m)`-Approximation Theorem (1966):**
    For any `m > 0`, any list of jobs `jobs`, and any valid schedule `assign`,
      `m * makespan (listSchedule hm jobs) ≤ (2 * m - 1) * makespan (scheduleLoads jobs assign)`. -/
theorem graham_list_scheduling_approx {m : Nat} (hm : 0 < m) (jobs : List Nat)
    (assign : Fin jobs.length → Fin m) :
    m * makespan (listSchedule hm jobs) ≤
      (2 * m - 1) * makespan (scheduleLoads jobs assign) := by
  have ⟨allJobs, hsum, hmem, htot, hmach⟩ :=
    listScheduleAux_inv hm [] jobs (fun _ => 0) grahamInv_init
  simp only [sumList, Nat.zero_add] at hsum
  let L := listSchedule hm jobs
  change totalLoad L = sumList allJobs at htot
  change ∀ i : Fin m, L i = 0 ∨ ∃ p ∈ allJobs, p ≤ L i ∧ ∀ k : Fin m, L i - p ≤ L k at hmach
  have htot_jobs : totalLoad L = sumList jobs := by
    rw [htot, hsum]
  have ⟨iStar, hiStar⟩ := exists_eq_makespan hm L
  rcases hmach iStar with hzero | ⟨p, hpmem_all, hple, hall⟩
  · -- Makespan is 0
    change m * makespan L ≤ (2 * m - 1) * makespan (scheduleLoads jobs assign)
    rw [← hiStar, hzero, Nat.mul_zero]
    exact Nat.zero_le _
  · -- Nonzero makespan: let `s = L iStar - p`, then `m * s + p ≤ totalLoad L = sumList jobs`
    have hpmem : p ∈ jobs := by
      rcases hmem p hpmem_all with hnil | hjobs
      · cases hnil
      · exact hjobs
    let opt := scheduleLoads jobs assign
    let s := L iStar - p
    have hptwise : ∀ k : Fin m, addJob (fun _ => s) iStar p k ≤ L k := by
      intro k
      unfold addJob
      by_cases hki : k = iStar
      · subst hki
        simp only [↓reduceIte]
        omega
      · simp only [hki, ↓reduceIte]
        exact hall k
    have htot_ge : m * s + p ≤ totalLoad L := by
      have h1 := totalLoad_mono hptwise
      rw [totalLoad_addJob, totalLoad_const] at h1
      exact h1
    have havg : sumList jobs ≤ m * makespan opt := average_load_lower_bound jobs assign
    have hjob : p ≤ makespan opt := job_lower_bound jobs assign p hpmem
    have hms_p : m * s + p ≤ m * makespan opt := by
      rw [htot_jobs] at htot_ge
      exact Nat.le_trans htot_ge havg
    have hmk : makespan L = s + p := by
      rw [← hiStar]
      omega
    have hmul_lhs : m * makespan L = (m * s + p) + (m - 1) * p := by
      rw [hmk, Nat.mul_add]
      have hmp : m * p = p + (m - 1) * p := by
        calc m * p = (1 + (m - 1)) * p := by congr 1; omega
          _ = 1 * p + (m - 1) * p := Nat.add_mul 1 (m - 1) p
          _ = p + (m - 1) * p := by rw [Nat.one_mul]
      omega
    have hmul_rhs : (2 * m - 1) * makespan opt = m * makespan opt + (m - 1) * makespan opt := by
      calc (2 * m - 1) * makespan opt = (m + (m - 1)) * makespan opt := by congr 1; omega
        _ = m * makespan opt + (m - 1) * makespan opt := Nat.add_mul m (m - 1) (makespan opt)
    have hjob_mul : (m - 1) * p ≤ (m - 1) * makespan opt :=
      Nat.mul_le_mul_left (m - 1) hjob
    change m * makespan L ≤ (2 * m - 1) * makespan opt
    rw [hmul_lhs, hmul_rhs]
    exact Nat.add_le_add hms_p hjob_mul

end Algorithms.GrahamListScheduling

#print axioms Algorithms.GrahamListScheduling.job_lower_bound
#print axioms Algorithms.GrahamListScheduling.average_load_lower_bound
#print axioms Algorithms.GrahamListScheduling.graham_list_scheduling_approx
