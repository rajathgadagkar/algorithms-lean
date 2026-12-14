/-
  Theorem 40: Sieve of Eratosthenes & Trial-Division Primality Correctness
  (Eratosthenes of Cyrene ~240 BCE)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.SieveOfEratosthenes

/-! ### Part 1: Primality Definition & Square-Root Divisor Lemma -/

/-- Standard definition of primality: `n ≥ 2` and its only natural divisors are `1` and `n`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Every integer `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  by_cases hp : IsPrime n
  · exact ⟨n, hp, Nat.dvd_refl n⟩
  · unfold IsPrime at hp
    -- Since `2 ≤ n` and `¬IsPrime n`, there is a nontrivial divisor `d` with `1 < d < n`.
    have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      -- Constructively search for the smallest divisor in `[2, n - 1]`.
      suffices ∀ m, m ≤ n → (∃ d, 2 ≤ d ∧ d < m ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < m → ¬(d ∣ n)) by
        rcases this n (Nat.le_refl n) with ⟨d, hd2, hdlt, hdvd⟩ | hnone
        · exact ⟨d, hdvd, by omega, by omega⟩
        · exfalso
          apply hp
          refine ⟨hn, fun d hdvd => ?_⟩
          have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hdpos : 0 < d := by
            by_cases h0 : d = 0
            · subst h0
              rcases hdvd with ⟨k, hk⟩
              omega
            · omega
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases hdn : d = n
            · exact Or.inr hdn
            · exfalso
              exact hnone d (by omega) (by omega) hdvd
      intro m _
      induction m with
      | zero =>
        exact Or.inr (fun d _ hlt => by omega)
      | succ m ih =>
        rcases ih (by omega) with ⟨d, hd2, hdlt, hdvd⟩ | hnone
        · exact Or.inl ⟨d, hd2, Nat.lt_succ_of_lt hdlt, hdvd⟩
        · by_cases hm2 : 2 ≤ m
          · by_cases hdiv : m ∣ n
            · exact Or.inl ⟨m, hm2, Nat.lt_succ_self m, hdiv⟩
            · refine Or.inr (fun d hd2 hdlt => ?_)
              by_cases hdm : d = m
              · subst hdm; exact hdiv
              · exact hnone d hd2 (by omega)
          · refine Or.inr (fun d hd2 hdlt => ?_)
            omega
    rcases hex with ⟨d, hdvd, hd1, hdn⟩
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      rcases hdvd with ⟨k, hk⟩
      omega
    have hd2 : 2 ≤ d := by omega
    have hdlt : d < n := by omega
    rcases exists_prime_dvd d hd2 with ⟨p, hp_prime, hpd⟩
    exact ⟨p, hp_prime, Nat.dvd_trans hpd hdvd⟩
termination_by n

/-- **Square-Root Divisor Lemma:**
    Every composite number `n ≥ 2` has a prime divisor `p` satisfying `p * p ≤ n`. -/
theorem sqrt_divisor_lemma (n : Nat) (hn : 2 ≤ n) (hcomp : ¬IsPrime n) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ p * p ≤ n := by
  -- Find a nontrivial divisor `d` with `2 ≤ d < n`.
  have hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
    suffices ∀ m, m ≤ n → (∃ d, 2 ≤ d ∧ d < m ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < m → ¬(d ∣ n)) by
      rcases this n (Nat.le_refl n) with h | hnone
      · exact h
      · exfalso
        apply hcomp
        refine ⟨hn, fun d hdvd => ?_⟩
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hd0 : d ≠ 0 := by
          intro h0; subst h0; rcases hdvd with ⟨k, hk⟩; omega
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exact False.elim (hnone d (by omega) (by omega) hdvd)
    intro m _
    induction m with
    | zero => exact Or.inr (fun _ _ h => by omega)
    | succ m ih =>
      rcases ih (by omega) with ⟨d, hd2, hdlt, hdvd⟩ | hnone
      · exact Or.inl ⟨d, hd2, Nat.lt_succ_of_lt hdlt, hdvd⟩
      · by_cases hm2 : 2 ≤ m
        · by_cases hdiv : m ∣ n
          · exact Or.inl ⟨m, hm2, Nat.lt_succ_self m, hdiv⟩
          · refine Or.inr (fun d hd2 hdlt => ?_)
            by_cases hdm : d = m
            · subst hdm; exact hdiv
            · exact hnone d hd2 (by omega)
        · exact Or.inr (fun d hd2 hdlt => by omega)
  rcases hex with ⟨d, hd2, hdlt, ⟨q, hq⟩⟩
  have hq2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · subst hq0; omega
    · by_cases hq1 : q = 1
      · subst hq1; omega
      · omega
  by_cases hdq : d ≤ q
  · rcases exists_prime_dvd d hd2 with ⟨p, hp_prime, hpd⟩
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have hsq : p * p ≤ n := by
      calc
        p * p ≤ d * d := Nat.mul_le_mul hple hple
        _ ≤ d * q := Nat.mul_le_mul_left d hdq
        _ = n := hq.symm
    exact ⟨p, hp_prime, Nat.dvd_trans hpd ⟨q, hq⟩, hsq⟩
  · have hqd : q ≤ d := by omega
    rcases exists_prime_dvd q hq2 with ⟨p, hp_prime, hpq⟩
    have hple : p ≤ q := Nat.le_of_dvd (by omega) hpq
    have hsq : p * p ≤ n := by
      calc
        p * p ≤ q * q := Nat.mul_le_mul hple hple
        _ ≤ q * d := Nat.mul_le_mul_left q hqd
        _ = d * q := Nat.mul_comm q d
        _ = n := hq.symm
    have hqn : q ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hq⟩
    exact ⟨p, hp_prime, Nat.dvd_trans hpq hqn, hsq⟩

/-! ### Part 2: Trial-Division Primality Test -/

/-- Helper checking that no integer `d` with `d ≥ start` and `d * d ≤ n` divides `n`. -/
def noDivFrom (n d : Nat) : Bool :=
  if h : d * d ≤ n then
    if n % d == 0 then false
    else
      have : n + 1 - (d + 1) < n + 1 - d := by
        have hdle : d ≤ n := by
          cases d with
          | zero => omega
          | succ k =>
            have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
            omega
        omega
      noDivFrom n (d + 1)
  else
    true
termination_by n + 1 - d

/-- Executable `O(√n)` trial-division primality test. -/
def isPrimeTrial (n : Nat) : Bool :=
  if n < 2 then false else noDivFrom n 2

private theorem noDivFrom_eq_true_iff (n d : Nat) (hd : 2 ≤ d) :
    noDivFrom n d = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬(k ∣ n) := by
  rw [noDivFrom]
  split
  · next hsq =>
    have hlt : n + 1 - (d + 1) < n + 1 - d := by
      have : d ≤ d * d := Nat.le_mul_self d
      omega
    have ih := noDivFrom_eq_true_iff n (d + 1) (by omega)
    by_cases hmod : n % d = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      exact hall d (Nat.le_refl d) hsq (Nat.dvd_of_mod_eq_zero hmod)
    · have hbeq : (n % d == 0) = false := beq_false_of_ne hmod
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hall k hdk hksq hdvd
        by_cases hkeq : k = d
        · subst hkeq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hall k (by omega) hksq hdvd
      · intro hall k hdk hksq
        exact hall k (by omega) hksq
  · next hnsq =>
    simp only [true_iff]
    intro k hdk hksq
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
termination_by n + 1 - d

/-- **Trial-Division Primality Correctness:**
    `isPrimeTrial n = true ↔ IsPrime n` for all `n : Nat`. -/
theorem isPrimeTrial_iff (n : Nat) : isPrimeTrial n = true ↔ IsPrime n := by
  unfold isPrimeTrial
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨h2, _⟩
    omega
  · simp only [hn, ↓reduceIte]
    rw [noDivFrom_eq_true_iff n 2 (Nat.le_refl 2)]
    constructor
    · intro hno
      by_cases hp : IsPrime n
      · exact hp
      · exfalso
        rcases sqrt_divisor_lemma n (by omega) hp with ⟨p, hp_prime, hpn, hpsq⟩
        exact hno p hp_prime.1 hpsq hpn
    · intro hp k hk2 hksq hkn
      rcases hp.2 k hkn with rfl | rfl
      · omega
      · have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

/-! ### Part 3: Executable Sieve of Eratosthenes & Complete Correctness -/

/-- Contiguous ascending list `[start, start + 1, ..., start + count - 1]`. -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 => start :: rangeFrom (start + 1) c

/-- Core Eratosthenes sieve step: keep the smallest remaining candidate `p`,
    remove all multiples of `p` from the tail, and recurse. -/
def sieveAux : List Nat → List Nat
  | [] => []
  | p :: rest =>
    have : (rest.filter (fun k => k % p != 0)).length < (p :: rest).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    p :: sieveAux (rest.filter (fun k => k % p != 0))
termination_by xs => xs.length

/-- **Executable Sieve of Eratosthenes:** returns all primes `≤ n` in strictly ascending order. -/
def sieve (n : Nat) : List Nat :=
  if n < 2 then [] else sieveAux (rangeFrom 2 (n - 1))

/-- Strictly increasing predicate on `List Nat`. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, x < y) ∧ StrictlySorted rest

/-- Non-decreasing (sorted) predicate on `List Nat`. -/
def Sorted : List Nat → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, x ≤ y) ∧ Sorted rest

/-- Duplicate-free predicate on `List Nat`. -/
def Nodup : List Nat → Prop
  | [] => True
  | x :: rest => x ∉ rest ∧ Nodup rest

theorem sorted_of_strictlySorted : ∀ {xs : List Nat}, StrictlySorted xs → Sorted xs
  | [], _ => trivial
  | _ :: _, ⟨hlt, hrest⟩ => ⟨fun y hy => Nat.le_of_lt (hlt y hy), sorted_of_strictlySorted hrest⟩

theorem nodup_of_strictlySorted : ∀ {xs : List Nat}, StrictlySorted xs → Nodup xs
  | [], _ => trivial
  | x :: _, ⟨hlt, hrest⟩ =>
    ⟨fun hx => Nat.lt_irrefl x (hlt x hx), nodup_of_strictlySorted hrest⟩

private theorem strictlySorted_filter (f : Nat → Bool) :
    ∀ {xs : List Nat}, StrictlySorted xs → StrictlySorted (xs.filter f)
  | [], _ => trivial
  | x :: rest, ⟨hlt, hrest⟩ => by
    simp only [List.filter]
    cases f x
    · exact strictlySorted_filter f hrest
    · refine ⟨fun y hy => ?_, strictlySorted_filter f hrest⟩
      exact hlt y (List.mem_filter.mp hy).1

private theorem mem_rangeFrom (start count k : Nat) :
    k ∈ rangeFrom start count ↔ start ≤ k ∧ k < start + count := by
  induction count generalizing start with
  | zero =>
    simp [rangeFrom]
  | succ c ih =>
    simp only [rangeFrom, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨h1, h2⟩) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : k = start
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

private theorem strictlySorted_rangeFrom (start count : Nat) :
    StrictlySorted (rangeFrom start count) := by
  induction count generalizing start with
  | zero => trivial
  | succ c ih =>
    refine ⟨fun y hy => ?_, ih (start + 1)⟩
    rw [mem_rangeFrom] at hy
    omega

/-- Sieve invariant: `xs` is strictly increasing, all entries are `≥ 2`,
    and every prime divisor of every entry in `xs` is also present in `xs`. -/
private def SieveInv (xs : List Nat) : Prop :=
  StrictlySorted xs ∧
  (∀ x ∈ xs, 2 ≤ x) ∧
  (∀ x ∈ xs, ∀ p, IsPrime p → p ∣ x → p ∈ xs)

private theorem sieveAux_subset (xs : List Nat) :
    ∀ k, k ∈ sieveAux xs → k ∈ xs := by
  match xs with
  | [] =>
    intro k hk
    rw [sieveAux] at hk
    exact hk
  | p :: rest =>
    intro k hk
    rw [sieveAux] at hk
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact List.Mem.head rest
    · have hlen : (rest.filter (fun k => k % p != 0)).length < (p :: rest).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have hsub := sieveAux_subset (rest.filter (fun k => k % p != 0)) k hmem
      exact List.Mem.tail p (List.mem_filter.mp hsub).1
termination_by xs.length

private theorem sieveAux_strictlySorted (xs : List Nat) (hs : StrictlySorted xs) :
    StrictlySorted (sieveAux xs) := by
  match xs with
  | [] =>
    rw [sieveAux]
    trivial
  | p :: rest =>
    rcases hs with ⟨hlt, hrest⟩
    rw [sieveAux]
    have hlen : (rest.filter (fun k => k % p != 0)).length < (p :: rest).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    have hfilt : StrictlySorted (rest.filter (fun k => k % p != 0)) :=
      strictlySorted_filter _ hrest
    refine ⟨fun y hy => ?_, sieveAux_strictlySorted _ hfilt⟩
    have hy' : y ∈ rest.filter (fun k => k % p != 0) := sieveAux_subset _ y hy
    exact hlt y (List.mem_filter.mp hy').1
termination_by xs.length

private theorem sieveAux_spec (xs : List Nat) (hinv : SieveInv xs) :
    ∀ k, k ∈ sieveAux xs ↔ k ∈ xs ∧ IsPrime k := by
  match xs with
  | [] =>
    intro k
    simp [sieveAux]
  | p :: rest =>
    rcases hinv with ⟨⟨hlt, hrest_sorted⟩, hge2, hclosed⟩
    have hp2 : 2 ≤ p := hge2 p (List.Mem.head rest)
    -- Step 1: The head `p` must be prime.
    have hp_prime : IsPrime p := by
      rcases exists_prime_dvd p hp2 with ⟨q, hq_prime, hqp⟩
      have hq_mem : q ∈ p :: rest := hclosed p (List.Mem.head rest) q hq_prime hqp
      rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · exact hq_prime
      · have hlt_pq : p < q := hlt q hq_rest
        have hle_qp : q ≤ p := Nat.le_of_dvd (by omega) hqp
        omega
    -- Step 2: The filtered tail preserves `SieveInv`.
    let rest' := rest.filter (fun k => k % p != 0)
    have hlen : rest'.length < (p :: rest).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    have hinv' : SieveInv rest' := by
      refine ⟨strictlySorted_filter _ hrest_sorted, ?_, ?_⟩
      · intro x hx
        exact hge2 x (List.Mem.tail p (List.mem_filter.mp hx).1)
      · intro x hx q hq_prime hqx
        have hx_rest : x ∈ rest := (List.mem_filter.mp hx).1
        have hxp_nz : x % p ≠ 0 := by
          have hb := (List.mem_filter.mp hx).2
          simpa using hb
        have hq_mem : q ∈ p :: rest := hclosed x (List.Mem.tail p hx_rest) q hq_prime hqx
        have hq_ne_p : q ≠ p := by
          intro heq
          subst heq
          exact hxp_nz (Nat.mod_eq_zero_of_dvd hqx)
        have hq_rest : q ∈ rest := by
          rcases List.mem_cons.mp hq_mem with rfl | h
          · exact False.elim (hq_ne_p rfl)
          · exact h
        have hqp_nz : q % p ≠ 0 := by
          intro hmod
          have hpdvdq : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
          rcases hq_prime.2 p hpdvdq with h1 | heq
          · omega
          · exact hq_ne_p heq.symm
        exact List.mem_filter.mpr ⟨hq_rest, by simpa using hqp_nz⟩
    have ih := sieveAux_spec rest' hinv'
    intro k
    rw [sieveAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hk_rest', hk_prime⟩)
      · exact ⟨List.Mem.head rest, hp_prime⟩
      · exact ⟨List.Mem.tail p (List.mem_filter.mp hk_rest').1, hk_prime⟩
    · intro ⟨hk_mem, hk_prime⟩
      rcases List.mem_cons.mp hk_mem with rfl | hk_rest
      · exact Or.inl rfl
      · right
        refine ⟨List.mem_filter.mpr ⟨hk_rest, ?_⟩, hk_prime⟩
        have hpk : p < k := hlt k hk_rest
        have hkp_nz : k % p ≠ 0 := by
          intro hmod
          have hpdvdk : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
          rcases hk_prime.2 p hpdvdk with h1 | heq <;> omega
        simpa using hkp_nz
termination_by xs.length

/-- **Soundness and Completeness of the Sieve of Eratosthenes:**
    For every `n : Nat` and every `k ≤ n`, `k ∈ sieve n ↔ IsPrime k`. -/
theorem sieve_mem_iff (n k : Nat) (hkn : k ≤ n) :
    k ∈ sieve n ↔ IsPrime k := by
  unfold sieve
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte, List.not_mem_nil, false_iff]
    intro ⟨hk2, _⟩
    omega
  · simp only [hn, ↓reduceIte]
    have hinv : SieveInv (rangeFrom 2 (n - 1)) := by
      refine ⟨strictlySorted_rangeFrom 2 (n - 1), ?_, ?_⟩
      · intro x hx
        rw [mem_rangeFrom] at hx
        omega
      · intro x hx p hp_prime hpx
        rw [mem_rangeFrom] at hx ⊢
        have hple : p ≤ x := Nat.le_of_dvd (by omega) hpx
        exact ⟨hp_prime.1, by omega⟩
    rw [sieveAux_spec _ hinv k, mem_rangeFrom]
    constructor
    · exact fun h => h.2
    · intro hk_prime
      exact ⟨⟨hk_prime.1, by omega⟩, hk_prime⟩

/-- Every element produced by `sieve n` is a prime `≤ n`. -/
theorem sieve_mem_iff_all (n k : Nat) :
    k ∈ sieve n ↔ k ≤ n ∧ IsPrime k := by
  constructor
  · intro hk
    have hk' := hk
    unfold sieve at hk'
    by_cases hn : n < 2
    · simp [hn] at hk'
    · simp only [hn, ↓reduceIte] at hk'
      have hsub := sieveAux_subset _ k hk'
      rw [mem_rangeFrom] at hsub
      have hkn : k ≤ n := by omega
      exact ⟨hkn, (sieve_mem_iff n k hkn).mp hk⟩
  · intro ⟨hkn, hp⟩
    exact (sieve_mem_iff n k hkn).mpr hp

/-- **Strictly Ascending Order:** `sieve n` is strictly sorted. -/
theorem sieve_strictlySorted (n : Nat) : StrictlySorted (sieve n) := by
  unfold sieve
  by_cases hn : n < 2
  · simp [hn, StrictlySorted]
  · simp only [hn, ↓reduceIte]
    exact sieveAux_strictlySorted _ (strictlySorted_rangeFrom 2 (n - 1))

/-- **Sortedness:** `sieve n` is sorted in non-decreasing order. -/
theorem sieve_sorted (n : Nat) : Sorted (sieve n) :=
  sorted_of_strictlySorted (sieve_strictlySorted n)

/-- **Duplicate-Freeness:** `sieve n` contains no duplicate elements. -/
theorem sieve_nodup (n : Nat) : Nodup (sieve n) :=
  nodup_of_strictlySorted (sieve_strictlySorted n)

end Algorithms.SieveOfEratosthenes

#print axioms Algorithms.SieveOfEratosthenes.exists_prime_dvd
#print axioms Algorithms.SieveOfEratosthenes.sqrt_divisor_lemma
#print axioms Algorithms.SieveOfEratosthenes.isPrimeTrial_iff
#print axioms Algorithms.SieveOfEratosthenes.sieve_mem_iff
#print axioms Algorithms.SieveOfEratosthenes.sieve_mem_iff_all
#print axioms Algorithms.SieveOfEratosthenes.sieve_sorted
#print axioms Algorithms.SieveOfEratosthenes.sieve_nodup
