/-
  Theorem 53: Cooley–Tukey Fast Fourier Transform (FFT / NTT) —
  Butterfly Equivalence & Cyclic Convolution Theorem
  (J. W. Cooley & J. W. Tukey, 1965, "An Algorithm for the Machine Calculation
   of Complex Fourier Series", Mathematics of Computation 19(90):297–301)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.DiscreteFourierTransformFFT

/-- Modular congruence over `Int`: `a ≡ b (mod m)`, defined as `m ∣ (a - b)`. -/
def Cong (m a b : Int) : Prop :=
  m ∣ (a - b)

/-- Integer power `ω ^ n` by natural exponent. -/
def intPow (ω : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow ω n * ω

/-- Finite sum `∑_{i=0}^{n-1} f(i)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- Principal `2^k`-th root of unity modulo `m`:
    for `k = 0`, `ω ≡ 1 (mod m)`;
    for `k + 1`, `ω^(2^k) ≡ -1 (mod m)` (which implies `ω^(2^(k+1)) ≡ 1 (mod m)`). -/
def IsPow2Root (m : Int) : Nat → Int → Prop
  | 0, ω => Cong m ω 1
  | k + 1, ω => Cong m (intPow ω (2 ^ k)) (-1)

/-- Naive length-`N` Discrete Fourier Transform (Number Theoretic Transform)
    evaluated at frequency index `j`. -/
def dft (N : Nat) (ω : Int) (a : Nat → Int) (j : Nat) : Int :=
  sumN N (fun i => a i * intPow ω (i * j))

/-- Radix-2 Cooley–Tukey Fast Fourier Transform on a vector of length `2^k`,
    splitting into even and odd sub-vectors and combining via the butterfly. -/
def fft : Nat → Int → (Nat → Int) → Nat → Int
  | 0, _, a, _ => a 0
  | k + 1, ω, a, j =>
      let half := 2 ^ k
      let E := fft k (ω * ω) (fun i => a (2 * i))
      let O := fft k (ω * ω) (fun i => a (2 * i + 1))
      if j < half then
        E j + intPow ω j * O j
      else
        E (j - half) - intPow ω (j - half) * O (j - half)

/-- Length-`N` cyclic convolution `(a * b)[r] = ∑_{i=0}^{N-1} a[i] · b[(r - i) mod N]`. -/
def cyclicConv (N : Nat) (a b : Nat → Int) (r : Nat) : Int :=
  sumN N (fun i => a i * b ((r + N - i) % N))

/-! ### Modular Congruence & Power Algebra -/

private theorem cong_refl (m a : Int) : Cong m a a :=
  ⟨0, by omega⟩

private theorem cong_symm {m a b : Int} (h : Cong m a b) : Cong m b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by rw [Int.mul_neg]; omega⟩

private theorem cong_trans {m a b c : Int} (h1 : Cong m a b) (h2 : Cong m b c) : Cong m a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩

private theorem cong_add {m a b c d : Int} (h1 : Cong m a b) (h2 : Cong m c d) :
    Cong m (a + c) (b + d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩

private theorem cong_sub {m a b c d : Int} (h1 : Cong m a b) (h2 : Cong m c d) :
    Cong m (a - c) (b - d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩

private theorem cong_mul {m a b c d : Int} (h1 : Cong m a b) (h2 : Cong m c d) :
    Cong m (a * c) (b * d) := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 * c + b * k2, ?_⟩
  have h : a * c - b * d = (a - b) * c + b * (c - d) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [h, hk1, hk2, Int.mul_add, Int.mul_assoc]
  have hcomm : b * (m * k2) = m * (b * k2) := by
    rw [← Int.mul_assoc, Int.mul_comm b m, Int.mul_assoc]
  rw [hcomm]

/-- Equivalence between `Cong m a b` and `a % m = b % m` for positive modulus `m > 0`. -/
theorem cong_iff_emod {m a b : Int} (_hm : 0 < m) : Cong m a b ↔ a % m = b % m := by
  constructor
  · intro ⟨k, hk⟩
    have ha : a = b + m * k := by omega
    rw [ha, Int.add_mul_emod_self_left]
  · intro h
    have ha : m * (a / m) + a % m = a := Int.mul_ediv_add_emod a m
    have hb : m * (b / m) + b % m = b := Int.mul_ediv_add_emod b m
    refine ⟨a / m - b / m, ?_⟩
    rw [Int.mul_sub]
    omega

private theorem intPow_add (ω : Int) (a : Nat) : ∀ b, intPow ω (a + b) = intPow ω a * intPow ω b
  | 0 => by simp [intPow]
  | b + 1 => by
      change intPow ω (a + b) * ω = intPow ω a * (intPow ω b * ω)
      rw [intPow_add ω a b, Int.mul_assoc]

private theorem intPow_mul (ω : Int) (a : Nat) : ∀ b, intPow ω (a * b) = intPow (intPow ω a) b
  | 0 => rfl
  | b + 1 => by
      rw [Nat.mul_succ, intPow_add, intPow, intPow_mul ω a b]

private theorem intPow_sq (ω : Int) (n : Nat) : intPow (ω * ω) n = intPow ω (2 * n) := by
  have h2 : ω * ω = intPow ω 2 := by simp [intPow]
  rw [h2, ← intPow_mul]

private theorem cong_intPow {m a b : Int} (h : Cong m a b) : ∀ n, Cong m (intPow a n) (intPow b n)
  | 0 => cong_refl m 1
  | n + 1 => cong_mul (cong_intPow h n) h

private theorem intPow_one : ∀ n : Nat, intPow 1 n = 1
  | 0 => rfl
  | n + 1 => by simp [intPow, intPow_one n]

/-- Squaring a principal `2^(k+1)`-th root of unity yields a principal `2^k`-th root of unity. -/
theorem isPow2Root_sq {m ω : Int} : ∀ {k : Nat}, IsPow2Root m (k + 1) ω → IsPow2Root m k (ω * ω)
  | 0, h => by
      simp only [IsPow2Root, Nat.pow_zero, intPow, Int.one_mul] at h ⊢
      have hsq := cong_mul h h
      simpa using hsq
  | k + 1, h => by
      simp only [IsPow2Root] at h ⊢
      rw [intPow_sq, ← Nat.pow_succ']
      exact h

/-- Every principal `2^k`-th root of unity satisfies `ω^(2^k) ≡ 1 (mod m)`. -/
theorem isPow2Root_pow_eq_one {m ω : Int} : ∀ {k : Nat}, IsPow2Root m k ω → Cong m (intPow ω (2 ^ k)) 1
  | 0, h => by simpa [IsPow2Root, intPow] using h
  | k + 1, h => by
      simp only [IsPow2Root] at h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow, intPow_add]
      have hsq := cong_mul h h
      simpa using hsq

/-! ### Finite Sum Lemmas -/

private theorem sumN_cong {m : Int} {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → Cong m (f i) (g i)) → Cong m (sumN n f) (sumN n g)
  | 0, _ => cong_refl m 0
  | n + 1, h =>
      cong_add (sumN_cong n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem sumN_add (f g : Nat → Int) :
    ∀ n, sumN n (fun i => f i + g i) = sumN n f + sumN n g
  | 0 => rfl
  | n + 1 => by
      simp only [sumN, sumN_add f g n]
      omega

private theorem sumN_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, sumN n (fun i => c * f i) = c * sumN n f
  | 0 => by simp [sumN]
  | n + 1 => by
      simp only [sumN, sumN_mul_left c f n, Int.mul_add]

private theorem sumN_mul_right (c : Int) (f : Nat → Int) :
    ∀ n, sumN n (fun i => f i * c) = sumN n f * c
  | 0 => by simp [sumN]
  | n + 1 => by
      simp only [sumN, sumN_mul_right c f n, Int.add_mul]

private theorem sumN_even_odd (f : Nat → Int) :
    ∀ n, sumN (2 * n) f = sumN n (fun i => f (2 * i)) + sumN n (fun i => f (2 * i + 1))
  | 0 => rfl
  | n + 1 => by
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2]
      simp only [sumN, sumN_even_odd f n]
      omega

private theorem sumN_swap (f : Nat → Nat → Int) (N : Nat) :
    ∀ M, sumN M (fun i => sumN N (fun j => f i j)) = sumN N (fun j => sumN M (fun i => f i j))
  | 0 => by
      have hzero : ∀ n, sumN n (fun _ => (0 : Int)) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih => simp [sumN, ih]
      simp [sumN, hzero]
  | M + 1 => by
      simp only [sumN, sumN_swap f N M, ← sumN_add]

private theorem sumN_split (f : Nat → Int) (a : Nat) :
    ∀ b, sumN (a + b) f = sumN a f + sumN b (fun t => f (a + t))
  | 0 => by simp [sumN]
  | b + 1 => by
      rw [Nat.add_succ]
      simp only [sumN, sumN_split f a b]
      omega

private theorem sumN_congr_eq {f g : Nat → Int} :
    ∀ n, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _ => rfl
  | n + 1, h => by
      simp only [sumN, sumN_congr_eq n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

private theorem sumN_cyclic_shift (N i : Nat) (hi : i < N) (g : Nat → Int) :
    sumN N (fun r => g ((r + N - i) % N)) = sumN N g := by
  have h1 : i + (N - i) = N := by omega
  have h2 : (N - i) + i = N := by omega
  have hsplitL : sumN N (fun r => g ((r + N - i) % N)) =
      sumN i (fun r => g ((r + N - i) % N)) +
      sumN (N - i) (fun t => g (((i + t) + N - i) % N)) := by
    have h := sumN_split (fun r => g ((r + N - i) % N)) i (N - i)
    rw [h1] at h
    exact h
  have hfirst : sumN i (fun r => g ((r + N - i) % N)) = sumN i (fun r => g ((N - i) + r)) := by
    apply sumN_congr_eq
    intro r hr
    have hmod : (r + N - i) % N = (N - i) + r := by
      have hlt : r + N - i < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [hmod]
  have hsecond : sumN (N - i) (fun t => g (((i + t) + N - i) % N)) = sumN (N - i) g := by
    apply sumN_congr_eq
    intro t ht
    have hmod : ((i + t) + N - i) % N = t := by
      have heq : (i + t) + N - i = t + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  have hsplitR : sumN N g = sumN (N - i) g + sumN i (fun r => g ((N - i) + r)) := by
    have h := sumN_split g (N - i) i
    rw [h2] at h
    exact h
  rw [hsplitL, hfirst, hsecond, hsplitR, Int.add_comm]

/-! ### Part 1: Cooley–Tukey Butterfly Equivalence -/

/-- **Cooley–Tukey FFT Butterfly Equivalence:** For every `k`, every principal
    `2^k`-th root of unity `ω` modulo `m`, every input vector `a`, and every
    frequency `j < 2^k`, `fft k ω a j ≡ dft (2^k) ω a j (mod m)`. -/
theorem fft_equiv_dft (m : Int) :
    ∀ (k : Nat) (ω : Int) (a : Nat → Int) (j : Nat),
      IsPow2Root m k ω →
      j < 2 ^ k →
      Cong m (fft k ω a j) (dft (2 ^ k) ω a j)
  | 0, ω, a, j, _, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [fft, dft, Nat.pow_zero, sumN, Nat.mul_zero, intPow, Int.zero_add, Int.mul_one]
      exact cong_refl m _
  | k + 1, ω, a, j, hroot, hj => by
      have hroot_sq : IsPow2Root m k (ω * ω) := isPow2Root_sq hroot
      have hpow_half : Cong m (intPow ω (2 ^ k)) (-1) := hroot
      have hpow_sq_one : Cong m (intPow (ω * ω) (2 ^ k)) 1 := isPow2Root_pow_eq_one hroot_sq
      have hsplit : dft (2 ^ (k + 1)) ω a j =
          sumN (2 ^ k) (fun i => a (2 * i) * intPow (ω * ω) (i * j)) +
          intPow ω j * sumN (2 ^ k) (fun i => a (2 * i + 1) * intPow (ω * ω) (i * j)) := by
        unfold dft
        rw [Nat.pow_succ', sumN_even_odd]
        rw [← sumN_mul_left]
        congr 1
        · apply sumN_congr_eq
          intro i _
          rw [intPow_sq, Nat.mul_assoc]
        · apply sumN_congr_eq
          intro i _
          rw [intPow_sq]
          have hexp : (2 * i + 1) * j = j + 2 * (i * j) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]
          rw [hexp, intPow_add]
          rw [← Int.mul_assoc, Int.mul_comm (a (2 * i + 1)) (intPow ω j), Int.mul_assoc]
      simp only [fft]
      split
      · rename_i hjlt
        have hE := fft_equiv_dft m k (ω * ω) (fun i => a (2 * i)) j hroot_sq hjlt
        have hO := fft_equiv_dft m k (ω * ω) (fun i => a (2 * i + 1)) j hroot_sq hjlt
        rw [hsplit]
        exact cong_add hE (cong_mul (cong_refl m _) hO)
      · rename_i hjge
        have hj'lt : j - 2 ^ k < 2 ^ k := by
          rw [Nat.pow_succ'] at hj
          omega
        have hj_eq : j = (j - 2 ^ k) + 2 ^ k := by omega
        have hE := fft_equiv_dft m k (ω * ω) (fun i => a (2 * i)) (j - 2 ^ k) hroot_sq hj'lt
        have hO := fft_equiv_dft m k (ω * ω) (fun i => a (2 * i + 1)) (j - 2 ^ k) hroot_sq hj'lt
        have hE_shift : Cong m (dft (2 ^ k) (ω * ω) (fun i => a (2 * i)) (j - 2 ^ k))
            (sumN (2 ^ k) (fun i => a (2 * i) * intPow (ω * ω) (i * j))) := by
          unfold dft
          apply sumN_cong
          intro i _
          have hexp : i * j = i * (j - 2 ^ k) + (2 ^ k) * i := by
            calc i * j = i * ((j - 2 ^ k) + 2 ^ k) := by rw [← hj_eq]
              _ = i * (j - 2 ^ k) + i * (2 ^ k) := Nat.mul_add _ _ _
              _ = i * (j - 2 ^ k) + (2 ^ k) * i := by rw [Nat.mul_comm i (2 ^ k)]
          rw [hexp, intPow_add, intPow_mul (ω * ω) (2 ^ k) i]
          have h1 : Cong m (intPow (intPow (ω * ω) (2 ^ k)) i) 1 := by
            rw [← intPow_one i]
            exact cong_intPow hpow_sq_one i
          have h2 : Cong m (a (2 * i) * intPow (ω * ω) (i * (j - 2 ^ k)) * 1)
              (a (2 * i) * intPow (ω * ω) (i * (j - 2 ^ k)) * intPow (intPow (ω * ω) (2 ^ k)) i) :=
            cong_mul (cong_refl m _) (cong_symm h1)
          simpa [Int.mul_assoc] using h2
        have hO_shift : Cong m (dft (2 ^ k) (ω * ω) (fun i => a (2 * i + 1)) (j - 2 ^ k))
            (sumN (2 ^ k) (fun i => a (2 * i + 1) * intPow (ω * ω) (i * j))) := by
          unfold dft
          apply sumN_cong
          intro i _
          have hexp : i * j = i * (j - 2 ^ k) + (2 ^ k) * i := by
            calc i * j = i * ((j - 2 ^ k) + 2 ^ k) := by rw [← hj_eq]
              _ = i * (j - 2 ^ k) + i * (2 ^ k) := Nat.mul_add _ _ _
              _ = i * (j - 2 ^ k) + (2 ^ k) * i := by rw [Nat.mul_comm i (2 ^ k)]
          rw [hexp, intPow_add, intPow_mul (ω * ω) (2 ^ k) i]
          have h1 : Cong m (intPow (intPow (ω * ω) (2 ^ k)) i) 1 := by
            rw [← intPow_one i]
            exact cong_intPow hpow_sq_one i
          have h2 : Cong m (a (2 * i + 1) * intPow (ω * ω) (i * (j - 2 ^ k)) * 1)
              (a (2 * i + 1) * intPow (ω * ω) (i * (j - 2 ^ k)) * intPow (intPow (ω * ω) (2 ^ k)) i) :=
            cong_mul (cong_refl m _) (cong_symm h1)
          simpa [Int.mul_assoc] using h2
        have htwiddle : Cong m (-(intPow ω (j - 2 ^ k))) (intPow ω j) := by
          have hpowj : intPow ω j = intPow ω (j - 2 ^ k) * intPow ω (2 ^ k) := by
            calc intPow ω j = intPow ω ((j - 2 ^ k) + 2 ^ k) := by rw [← hj_eq]
              _ = intPow ω (j - 2 ^ k) * intPow ω (2 ^ k) := intPow_add ω _ _
          rw [hpowj]
          have h := cong_mul (cong_refl m (intPow ω (j - 2 ^ k))) (cong_symm hpow_half)
          simpa [Int.mul_neg, Int.mul_one] using h
        rw [hsplit]
        have h1 : Cong m (fft k (ω * ω) (fun i => a (2 * i)) (j - 2 ^ k))
            (sumN (2 ^ k) (fun i => a (2 * i) * intPow (ω * ω) (i * j))) :=
          cong_trans hE hE_shift
        have h2 : Cong m (fft k (ω * ω) (fun i => a (2 * i + 1)) (j - 2 ^ k))
            (sumN (2 ^ k) (fun i => a (2 * i + 1) * intPow (ω * ω) (i * j))) :=
          cong_trans hO hO_shift
        have hneg : fft k (ω * ω) (fun i => a (2 * i)) (j - 2 ^ k) -
              intPow ω (j - 2 ^ k) * fft k (ω * ω) (fun i => a (2 * i + 1)) (j - 2 ^ k) =
            fft k (ω * ω) (fun i => a (2 * i)) (j - 2 ^ k) +
              (-(intPow ω (j - 2 ^ k))) * fft k (ω * ω) (fun i => a (2 * i + 1)) (j - 2 ^ k) := by
          rw [Int.neg_mul, Int.sub_eq_add_neg]
        rw [hneg]
        exact cong_add h1 (cong_mul htwiddle h2)

/-- Remainder form of Cooley–Tukey FFT Butterfly Equivalence for `m > 0`. -/
theorem fft_emod_eq_dft_emod {m : Int} (hm : 0 < m) (k : Nat) (ω : Int) (a : Nat → Int) (j : Nat)
    (hroot : IsPow2Root m k ω) (hj : j < 2 ^ k) :
    fft k ω a j % m = dft (2 ^ k) ω a j % m :=
  (cong_iff_emod hm).mp (fft_equiv_dft m k ω a j hroot hj)

/-! ### Part 2: Cyclic Convolution Theorem -/

/-- **Cyclic Convolution Theorem for DFT:** If `ω^N ≡ 1 (mod m)`, then the DFT
    of the cyclic convolution `cyclicConv N a b` is congruent modulo `m` to the
    pointwise product of the DFTs of `a` and `b`. -/
theorem dft_cyclicConv (m : Int) (N : Nat) (ω : Int) (a b : Nat → Int) (j : Nat)
    (hωN : Cong m (intPow ω N) 1) :
    Cong m (dft N ω (cyclicConv N a b) j) (dft N ω a j * dft N ω b j) := by
  have h1 : dft N ω (cyclicConv N a b) j =
      sumN N (fun i => a i * sumN N (fun r => b ((r + N - i) % N) * intPow ω (r * j))) := by
    unfold dft cyclicConv
    calc sumN N (fun r => sumN N (fun i => a i * b ((r + N - i) % N)) * intPow ω (r * j))
        = sumN N (fun r => sumN N (fun i => a i * b ((r + N - i) % N) * intPow ω (r * j))) := by
            apply sumN_congr_eq
            intro r _
            rw [← sumN_mul_right]
      _ = sumN N (fun i => sumN N (fun r => a i * b ((r + N - i) % N) * intPow ω (r * j))) :=
            sumN_swap _ N N
      _ = sumN N (fun i => a i * sumN N (fun r => b ((r + N - i) % N) * intPow ω (r * j))) := by
            apply sumN_congr_eq
            intro i _
            rw [← sumN_mul_left]
            apply sumN_congr_eq
            intro r _
            rw [Int.mul_assoc]
  rw [h1]
  have h2 : Cong m
      (sumN N (fun i => a i * sumN N (fun r => b ((r + N - i) % N) * intPow ω (r * j))))
      (sumN N (fun i => a i * (intPow ω (i * j) *
        sumN N (fun r => b ((r + N - i) % N) * intPow ω (((r + N - i) % N) * j))))) := by
    apply sumN_cong
    intro i hi
    apply cong_mul (cong_refl m _)
    rw [← sumN_mul_left]
    apply sumN_cong
    intro r hr
    have hpow : Cong m (intPow ω (r * j)) (intPow ω (i * j) * intPow ω (((r + N - i) % N) * j)) := by
      by_cases hir : i ≤ r
      · have hmod : (r + N - i) % N = r - i := by
          have heq : r + N - i = (r - i) + N := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, ← intPow_add, ← Nat.add_mul]
        have hsum : i + (r - i) = r := by omega
        rw [hsum]
        exact cong_refl m _
      · have hmod : (r + N - i) % N = r + N - i := Nat.mod_eq_of_lt (by omega)
        rw [hmod, ← intPow_add, ← Nat.add_mul]
        have hsum : i + (r + N - i) = r + N := by omega
        rw [hsum, Nat.add_mul, intPow_add, intPow_mul ω N j]
        have h1pow : Cong m (intPow (intPow ω N) j) 1 := by
          rw [← intPow_one j]
          exact cong_intPow hωN j
        have hmul := cong_mul (cong_refl m (intPow ω (r * j))) (cong_symm h1pow)
        simpa using hmul
    have hstep := cong_mul (cong_refl m (b ((r + N - i) % N))) hpow
    have hcomm : b ((r + N - i) % N) * (intPow ω (i * j) * intPow ω (((r + N - i) % N) * j)) =
        intPow ω (i * j) * (b ((r + N - i) % N) * intPow ω (((r + N - i) % N) * j)) := by
      rw [← Int.mul_assoc, Int.mul_comm (b ((r + N - i) % N)) (intPow ω (i * j)), Int.mul_assoc]
    rw [← hcomm]
    exact hstep
  have h3 : sumN N (fun i => a i * (intPow ω (i * j) *
        sumN N (fun r => b ((r + N - i) % N) * intPow ω (((r + N - i) % N) * j)))) =
      dft N ω a j * dft N ω b j := by
    unfold dft
    rw [← sumN_mul_right]
    apply sumN_congr_eq
    intro i hi
    rw [sumN_cyclic_shift N i hi (fun k => b k * intPow ω (k * j)), Int.mul_assoc]
  rw [← h3]
  exact h2

/-- **Cyclic Convolution Theorem for Cooley–Tukey FFT:** For any `k`, principal
    `2^k`-th root of unity `ω` modulo `m`, and `j < 2^k`, the FFT of the cyclic
    convolution equals the pointwise product of the FFTs modulo `m`. -/
theorem fft_cyclicConv (m : Int) (k : Nat) (ω : Int) (a b : Nat → Int) (j : Nat)
    (hroot : IsPow2Root m k ω) (hj : j < 2 ^ k) :
    Cong m (fft k ω (cyclicConv (2 ^ k) a b) j) (fft k ω a j * fft k ω b j) := by
  have h1 := fft_equiv_dft m k ω (cyclicConv (2 ^ k) a b) j hroot hj
  have h2 := dft_cyclicConv m (2 ^ k) ω a b j (isPow2Root_pow_eq_one hroot)
  have h3 := cong_mul
    (cong_symm (fft_equiv_dft m k ω a j hroot hj))
    (cong_symm (fft_equiv_dft m k ω b j hroot hj))
  exact cong_trans (cong_trans h1 h2) h3

end Algorithms.DiscreteFourierTransformFFT

#print axioms Algorithms.DiscreteFourierTransformFFT.cong_iff_emod
#print axioms Algorithms.DiscreteFourierTransformFFT.isPow2Root_sq
#print axioms Algorithms.DiscreteFourierTransformFFT.isPow2Root_pow_eq_one
#print axioms Algorithms.DiscreteFourierTransformFFT.fft_equiv_dft
#print axioms Algorithms.DiscreteFourierTransformFFT.fft_emod_eq_dft_emod
#print axioms Algorithms.DiscreteFourierTransformFFT.dft_cyclicConv
#print axioms Algorithms.DiscreteFourierTransformFFT.fft_cyclicConv
