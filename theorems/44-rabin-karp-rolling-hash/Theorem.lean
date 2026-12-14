namespace Algorithms.RabinKarpRollingHash

/-- Unreduced polynomial evaluation in base `base` using Horner's rule. -/
def polyValAux (base acc : Nat) : List Nat → Nat
  | [] => acc
  | c :: cs => polyValAux base (acc * base + c) cs

/-- Unreduced polynomial value of a sequence of natural-number characters. -/
def polyVal (base : Nat) (s : List Nat) : Nat :=
  polyValAux base 0 s

/-- Modular polynomial hash computed iteratively via Horner's rule. -/
def polyHashAux (base mod acc : Nat) : List Nat → Nat
  | [] => acc % mod
  | c :: cs => polyHashAux base mod ((acc * base + c) % mod) cs

/-- Polynomial hash of `s` with base `base` and modulus `mod`. -/
def polyHash (base mod : Nat) (s : List Nat) : Nat :=
  polyHashAux base mod 0 s

theorem polyValAux_append (base : Nat) :
    ∀ (s : List Nat) (acc d : Nat),
      polyValAux base acc (s ++ [d]) = polyValAux base acc s * base + d
  | [], acc, d => by simp [polyValAux]
  | c :: cs, acc, d => by
    simp only [List.cons_append, polyValAux]
    exact polyValAux_append base cs (acc * base + c) d

theorem polyVal_snoc (base : Nat) (s : List Nat) (d : Nat) :
    polyVal base (s ++ [d]) = polyVal base s * base + d :=
  polyValAux_append base s 0 d

theorem polyValAux_add (base : Nat) :
    ∀ (s : List Nat) (a b : Nat),
      polyValAux base (a + b) s = polyValAux base a s + b * base ^ s.length
  | [], a, b => by simp [polyValAux]
  | c :: cs, a, b => by
    simp only [polyValAux, List.length_cons]
    have h1 : (a + b) * base + c = (a * base + c) + b * base := by
      rw [Nat.add_mul]
      omega
    rw [h1, polyValAux_add base cs (a * base + c) (b * base)]
    rw [Nat.pow_succ, Nat.mul_assoc]
    have hcomm : base * base ^ cs.length = base ^ cs.length * base := Nat.mul_comm _ _
    rw [← hcomm, ← Nat.mul_assoc]

theorem polyVal_cons (base c : Nat) (s : List Nat) :
    polyVal base (c :: s) = polyVal base s + c * base ^ s.length := by
  unfold polyVal
  simp only [polyValAux, Nat.zero_mul, Nat.zero_add]
  have h := polyValAux_add base s 0 c
  simpa using h

theorem polyHashAux_eq_mod (base mod : Nat) :
    ∀ (s : List Nat) (acc : Nat),
      polyHashAux base mod (acc % mod) s = polyValAux base acc s % mod
  | [], acc => by simp [polyHashAux, polyValAux]
  | c :: cs, acc => by
    simp only [polyHashAux, polyValAux]
    have hmod : (acc % mod * base + c) % mod = (acc * base + c) % mod := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmod]
    exact polyHashAux_eq_mod base mod cs (acc * base + c)

/-- `polyHash` equals `polyVal` reduced modulo `mod`. -/
theorem polyHash_eq_polyVal_mod (base mod : Nat) (s : List Nat) :
    polyHash base mod s = polyVal base s % mod := by
  unfold polyHash polyVal
  have h := polyHashAux_eq_mod base mod s 0
  simpa using h

/-- Zero false negatives: equal strings always have equal polynomial hashes. -/
theorem polyHash_eq_of_eq (base mod : Nat) {s₁ s₂ : List Nat} (h : s₁ = s₂) :
    polyHash base mod s₁ = polyHash base mod s₂ :=
  congrArg (polyHash base mod) h

/--
O(1) rolling hash update: removes leading character `outChar` (weighted by `pow = base^k % mod`)
and shifts in trailing character `inChar`, without natural-number underflow.
-/
def rollHash (base mod pow h outChar inChar : Nat) : Nat :=
  let removed := (h + mod - (outChar * pow) % mod) % mod
  (removed * base + inChar) % mod

/-- Rolling Hash Algebraic Invariant: rolling `polyHash (c :: w)` yields `polyHash (w ++ [d])`. -/
theorem rollHash_invariant (base mod : Nat) (hmod : 0 < mod)
    (c d : Nat) (w : List Nat) :
    rollHash base mod (base ^ w.length % mod) (polyHash base mod (c :: w)) c d =
    polyHash base mod (w ++ [d]) := by
  rw [polyHash_eq_polyVal_mod, polyHash_eq_polyVal_mod]
  rw [polyVal_cons, polyVal_snoc]
  unfold rollHash
  dsimp only
  have hterm : (c * (base ^ w.length % mod)) % mod = (c * base ^ w.length) % mod := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hterm]
  have hr : polyVal base w % mod < mod := Nat.mod_lt _ hmod
  have ht : (c * base ^ w.length) % mod < mod := Nat.mod_lt _ hmod
  have hh : (polyVal base w + c * base ^ w.length) % mod =
      (polyVal base w % mod + (c * base ^ w.length) % mod) % mod := Nat.add_mod _ _ _
  rw [hh]
  have hremoved :
      (((polyVal base w % mod + (c * base ^ w.length) % mod) % mod) + mod -
        (c * base ^ w.length) % mod) % mod = polyVal base w % mod := by
    by_cases hlt : polyVal base w % mod + (c * base ^ w.length) % mod < mod
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 :
          polyVal base w % mod + (c * base ^ w.length) % mod + mod -
            (c * base ^ w.length) % mod = polyVal base w % mod + mod := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have hge : mod ≤ polyVal base w % mod + (c * base ^ w.length) % mod := by omega
      have hlt2 : polyVal base w % mod + (c * base ^ w.length) % mod - mod < mod := by omega
      have hmod_rt :
          (polyVal base w % mod + (c * base ^ w.length) % mod) % mod =
            polyVal base w % mod + (c * base ^ w.length) % mod - mod := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod_rt]
      have h1 :
          polyVal base w % mod + (c * base ^ w.length) % mod - mod + mod -
            (c * base ^ w.length) % mod = polyVal base w % mod := by omega
      rw [h1, Nat.mod_eq_of_lt hr]
  rw [hremoved]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- Contiguous window of length `len` starting at index `i`. -/
def window (s : List Nat) (i len : Nat) : List Nat :=
  (s.drop i).take len

/-- `MatchesAt pat txt i` holds iff `pat` occurs in `txt` starting at index `i`. -/
def MatchesAt (pat txt : List Nat) (i : Nat) : Prop :=
  i + pat.length ≤ txt.length ∧ window txt i pat.length = pat

theorem window_length (s : List Nat) (i len : Nat) (h : i + len ≤ s.length) :
    (window s i len).length = len := by
  unfold window
  simp only [List.length_take, List.length_drop]
  omega

theorem drop_eq_cons_getD :
    ∀ (s : List Nat) (i : Nat),
      i < s.length → s.drop i = s.getD i 0 :: s.drop (i + 1)
  | [], i, hi => by simp at hi
  | x :: xs, 0, _ => by simp [List.getD]
  | x :: xs, i + 1, hi => by
    simp only [List.drop_succ_cons, List.getD_cons_succ]
    exact drop_eq_cons_getD xs i (by simpa using hi)

theorem window_cons_split (s : List Nat) (i m : Nat) (hm : 0 < m) (hi : i + m ≤ s.length) :
    window s i m = s.getD i 0 :: window s (i + 1) (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
    unfold window
    rw [drop_eq_cons_getD s i (by omega)]
    simp

theorem take_succ_eq_append_getD :
    ∀ (l : List Nat) (k : Nat),
      k < l.length → l.take (k + 1) = l.take k ++ [l.getD k 0]
  | [], k, hk => by simp at hk
  | x :: xs, 0, _ => by simp [List.getD]
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
    rw [take_succ_eq_append_getD xs k (by simpa using hk)]

theorem getD_drop (s : List Nat) :
    ∀ (i k : Nat), (s.drop i).getD k 0 = s.getD (i + k) 0 := by
  induction s with
  | nil =>
    intro i k
    simp [List.getD]
  | cons x xs ih =>
    intro i k
    cases i with
    | zero => simp [List.getD]
    | succ i' =>
      simp only [List.drop_succ_cons]
      have h := ih i' k
      have hidx : i' + 1 + k = (i' + k) + 1 := by omega
      rw [hidx, List.getD_cons_succ]
      exact h

theorem window_snoc_split (s : List Nat) (i m : Nat) (hm : 0 < m) (hi : i + m < s.length) :
    window s (i + 1) m = window s (i + 1) (m - 1) ++ [s.getD (i + m) 0] := by
  cases m with
  | zero => omega
  | succ k =>
    unfold window
    have hlen : k < (s.drop (i + 1)).length := by
      simp only [List.length_drop]
      omega
    rw [take_succ_eq_append_getD (s.drop (i + 1)) k hlen]
    rw [getD_drop]
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx]
    simp

/-- Helper for empty pattern: returns `[0, 1, ..., n]`. -/
def allIndices : Nat → List Nat
  | 0 => [0]
  | n + 1 => allIndices n ++ [n + 1]

theorem mem_allIndices (n i : Nat) : i ∈ allIndices n ↔ i ≤ n := by
  induction n with
  | zero =>
    simp [allIndices]
  | succ k ih =>
    simp only [allIndices, List.mem_append, List.mem_singleton, ih]
    omega

/--
Rabin–Karp scan loop: scans `rem + 1` consecutive windows starting at index `i`,
updating the rolling hash in $O(1)$ per step and verifying exact equality only on hash hits.
-/
def rabinKarpLoop (base mod pow patHash : Nat) (pat txt : List Nat)
    (i h : Nat) : Nat → List Nat
  | 0 =>
    if h == patHash && window txt i pat.length == pat then [i] else []
  | rem + 1 =>
    let cur := if h == patHash && window txt i pat.length == pat then [i] else []
    let h' := rollHash base mod pow h (txt.getD i 0) (txt.getD (i + pat.length) 0)
    cur ++ rabinKarpLoop base mod pow patHash pat txt (i + 1) h' rem

/-- Rabin–Karp string matching algorithm returning all starting indices where `pat` matches `txt`. -/
def rabinKarp (base mod : Nat) (pat txt : List Nat) : List Nat :=
  if pat.length == 0 then
    allIndices txt.length
  else if txt.length < pat.length then
    []
  else
    let m := pat.length
    let patHash := polyHash base mod pat
    let pow := base ^ (m - 1) % mod
    let h0 := polyHash base mod (window txt 0 m)
    rabinKarpLoop base mod pow patHash pat txt 0 h0 (txt.length - m)

theorem rabinKarpLoop_mem (base mod : Nat) (hmod : 0 < mod)
    (pat txt : List Nat) (hpat : 0 < pat.length) :
    ∀ (rem i h : Nat),
      i + rem + pat.length ≤ txt.length →
      h = polyHash base mod (window txt i pat.length) →
      ∀ j : Nat,
        j ∈ rabinKarpLoop base mod (base ^ (pat.length - 1) % mod)
              (polyHash base mod pat) pat txt i h rem ↔
        (i ≤ j ∧ j ≤ i + rem ∧ window txt j pat.length = pat) := by
  intro rem
  induction rem with
  | zero =>
    intro i h _ hh j
    simp only [rabinKarpLoop]
    constructor
    · intro hmem
      split at hmem
      · rename_i hcond
        simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨Nat.le_refl _, Nat.le_refl _, hcond.2⟩
      · simp at hmem
    · rintro ⟨hij, hji, hwin⟩
      have heq : j = i := by omega
      subst heq
      have hheq : h = polyHash base mod pat := by
        rw [hh, hwin]
      simp [hheq, hwin]
  | succ rem ih =>
    intro i h hbound hh j
    simp only [rabinKarpLoop]
    have hlt : i + pat.length < txt.length := by omega
    have hcons := window_cons_split txt i pat.length hpat (by omega)
    have hsnoc := window_snoc_split txt i pat.length hpat hlt
    have hwlen : (window txt (i + 1) (pat.length - 1)).length = pat.length - 1 :=
      window_length txt (i + 1) (pat.length - 1) (by omega)
    have hh' :
        rollHash base mod (base ^ (pat.length - 1) % mod) h
          (txt.getD i 0) (txt.getD (i + pat.length) 0) =
        polyHash base mod (window txt (i + 1) pat.length) := by
      have hroll := rollHash_invariant base mod hmod (txt.getD i 0) (txt.getD (i + pat.length) 0)
        (window txt (i + 1) (pat.length - 1))
      rw [hwlen, ← hcons, ← hsnoc, ← hh] at hroll
      exact hroll
    have hrec := ih (i + 1)
      (rollHash base mod (base ^ (pat.length - 1) % mod) h
        (txt.getD i 0) (txt.getD (i + pat.length) 0))
      (by omega) hh' j
    rw [List.mem_append, hrec]
    constructor
    · intro hmem
      rcases hmem with hcur | htail
      · split at hcur
        · rename_i hcond
          simp only [List.mem_singleton] at hcur
          subst hcur
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact ⟨Nat.le_refl _, by omega, hcond.2⟩
        · simp at hcur
      · exact ⟨by omega, by omega, htail.2.2⟩
    · rintro ⟨hij, hjhi, hwin⟩
      by_cases hji : j = i
      · subst hji
        left
        have hheq : h = polyHash base mod pat := by
          rw [hh, hwin]
        simp [hheq, hwin]
      · right
        exact ⟨by omega, by omega, hwin⟩

/-- Exact Match Soundness and Completeness of Rabin–Karp. -/
theorem rabinKarp_mem_iff (base mod : Nat) (hmod : 0 < mod)
    (pat txt : List Nat) (i : Nat) :
    i ∈ rabinKarp base mod pat txt ↔ MatchesAt pat txt i := by
  unfold rabinKarp MatchesAt
  by_cases hpat0 : pat.length = 0
  · simp only [hpat0, beq_self_eq_true, ↓reduceIte, mem_allIndices, Nat.add_zero]
    have hpatNil : pat = [] := List.eq_nil_of_length_eq_zero hpat0
    subst hpatNil
    simp [window]
  · have hpatPos : 0 < pat.length := by omega
    have hbeq : (pat.length == 0) = false := beq_false_of_ne hpat0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hshort : txt.length < pat.length
    · simp only [hshort, ↓reduceIte, List.not_mem_nil, false_iff]
      intro h
      omega
    · simp only [hshort, ↓reduceIte]
      have hloop := rabinKarpLoop_mem base mod hmod pat txt hpatPos
        (txt.length - pat.length) 0 (polyHash base mod (window txt 0 pat.length))
        (by omega) rfl i
      rw [hloop]
      constructor
      · rintro ⟨_, hle, hwin⟩
        exact ⟨by omega, hwin⟩
      · rintro ⟨hle, hwin⟩
        exact ⟨Nat.zero_le _, by omega, hwin⟩

end Algorithms.RabinKarpRollingHash

#print axioms Algorithms.RabinKarpRollingHash.polyHash_eq_polyVal_mod
#print axioms Algorithms.RabinKarpRollingHash.polyHash_eq_of_eq
#print axioms Algorithms.RabinKarpRollingHash.rollHash_invariant
#print axioms Algorithms.RabinKarpRollingHash.rabinKarp_mem_iff
