/-
  Theorem 92: Euler's Totient Theorem, Modular Inverse & RSA Round-Trip
  Pure Lean 4 (v4.36.0), zero external dependencies.
-/

namespace Algorithms.EulerTotientRsa

/-- Primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Extended Euclidean algorithm returning Bézout coefficients `(u, v)`
    satisfying `u * a + v * b = Nat.gcd a b`. -/
def egcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let (u, v) := egcd b (a % b)
    (v, u - v * ((a / b : Nat) : Int))
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero (by assumption))

theorem egcd_spec (a b : Nat) :
    (egcd a b).1 * (a : Int) + (egcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  unfold egcd
  split
  · rename_i hb
    subst hb
    simp [Nat.gcd_zero_right]
  · rename_i hb
    have ih := egcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hdiv_nat : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
      have h1 : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Nat.cast hdiv_nat
      rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at h1
      exact h1.symm
    dsimp only
    rw [hgcd, ← ih]
    rw [hdiv, Int.mul_add, Int.sub_mul]
    have hmul : (egcd b (a % b)).2 * (↑(a / b) * (b : Int)) =
        (egcd b (a % b)).2 * ↑(a / b) * (b : Int) := (Int.mul_assoc _ _ _).symm
    omega
termination_by b
decreasing_by
  rename_i hb
  exact Nat.mod_lt a (Nat.pos_of_ne_zero hb)

/-- Modular inverse of `a` modulo `m` computed from `egcd`. -/
def modInv (a m : Nat) : Nat :=
  if m = 0 then 0
  else (((egcd a m).1 % (m : Int) + (m : Int)) % (m : Int)).toNat

/-- If `Nat.gcd a m = 1` and `m ∣ a * b`, then `m ∣ b`. -/
theorem coprime_dvd_of_dvd_mul {a b m : Nat} (hcop : Nat.gcd a m = 1) (hdvd : m ∣ a * b) :
    m ∣ b := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := egcd_spec a m
  rw [hcop] at hbez
  have hb : (b : Int) = (m : Int) * ((egcd a m).1 * (k : Int) + (egcd a m).2 * (b : Int)) := by
    have h1 : (b : Int) = ((egcd a m).1 * (a : Int) + (egcd a m).2 * (m : Int)) * (b : Int) := by
      rw [hbez]; simp
    have hab : (a : Int) * (b : Int) = (m : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa [Int.natCast_mul] using this
    calc (b : Int)
        = ((egcd a m).1 * (a : Int) + (egcd a m).2 * (m : Int)) * (b : Int) := h1
      _ = (egcd a m).1 * ((a : Int) * (b : Int)) + (m : Int) * ((egcd a m).2 * (b : Int)) := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (egcd a m).2 (m : Int)]
      _ = (egcd a m).1 * ((m : Int) * (k : Int)) + (m : Int) * ((egcd a m).2 * (b : Int)) := by
          rw [hab]
      _ = (m : Int) * ((egcd a m).1 * (k : Int) + (egcd a m).2 * (b : Int)) := by
          rw [Int.mul_add, Int.mul_left_comm (egcd a m).1 (m : Int)]
  have hdvd_int : (m : Int) ∣ (b : Int) := ⟨_, hb⟩
  exact Int.ofNat_dvd.mp hdvd_int

/-- Coprimality is preserved under multiplication. -/
theorem coprime_mul_left {a b m : Nat} (ha : Nat.gcd a m = 1) (hb : Nat.gcd b m = 1) :
    Nat.gcd (a * b) m = 1 := by
  have hd1 : Nat.gcd (a * b) m ∣ a * b := Nat.gcd_dvd_left (a * b) m
  have hd2 : Nat.gcd (a * b) m ∣ m := Nat.gcd_dvd_right (a * b) m
  have hg_a : Nat.gcd a (Nat.gcd (a * b) m) = 1 := by
    have h := Nat.dvd_gcd (Nat.gcd_dvd_left a (Nat.gcd (a * b) m))
      (Nat.dvd_trans (Nat.gcd_dvd_right a (Nat.gcd (a * b) m)) hd2)
    rw [ha] at h
    exact Nat.dvd_one.mp h
  have hd_b : Nat.gcd (a * b) m ∣ b := coprime_dvd_of_dvd_mul hg_a hd1
  have h1 : Nat.gcd (a * b) m ∣ Nat.gcd b m := Nat.dvd_gcd hd_b hd2
  rw [hb] at h1
  exact Nat.dvd_one.mp h1

/-- Cancellation of a coprime factor modulo `m`. -/
theorem coprime_mod_cancel {a x y m : Nat} (hcop : Nat.gcd a m = 1)
    (heq : (a * x) % m = (a * y) % m) : x % m = y % m := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.mod_zero] at heq ⊢
    have ha1 : a = 1 := by simpa [Nat.gcd_zero_right] using hcop
    subst ha1; omega
  · have hsub : ∀ u v, v ≤ u → (a * u) % m = (a * v) % m → u % m = v % m := by
      intro u v hvu huv
      have hdvd : m ∣ a * (u - v) := by
        rw [Nat.mul_sub_left_distrib]
        have h1 : m * ((a * u) / m) + (a * u) % m = a * u := Nat.div_add_mod _ _
        have h2 : m * ((a * v) / m) + (a * v) % m = a * v := Nat.div_add_mod _ _
        refine ⟨(a * u) / m - (a * v) / m, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdm : m ∣ u - v := coprime_dvd_of_dvd_mul hcop hdvd
      rcases hdm with ⟨k, hk⟩
      have hu : u = v + m * k := by omega
      rw [hu, Nat.add_mul_mod_self_left]
    by_cases hxy : y ≤ x
    · exact hsub x y hxy heq
    · exact (hsub y x (by omega) heq.symm).symm

/-- Specification of `modInv`: for `m > 1` and `Nat.gcd a m = 1`, `modInv a m < m`
    and `(a * modInv a m) % m = 1`. -/
theorem modInv_spec {a m : Nat} (hm : 1 < m) (hcop : Nat.gcd a m = 1) :
    modInv a m < m ∧ (a * modInv a m) % m = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : Int) < (m : Int) := by omega
  have hnonneg : 0 ≤ ((egcd a m).1 % (m : Int) + (m : Int)) % (m : Int) :=
    Int.emod_nonneg _ (by omega)
  have hlt_int : ((egcd a m).1 % (m : Int) + (m : Int)) % (m : Int) < (m : Int) :=
    Int.emod_lt_of_pos _ hmpos
  have hinv_eq : (modInv a m : Int) = ((egcd a m).1 % (m : Int) + (m : Int)) % (m : Int) := by
    unfold modInv
    split
    · omega
    · exact Int.toNat_of_nonneg hnonneg
  constructor
  · omega
  · have hbez := egcd_spec a m
    rw [hcop] at hbez
    have hcong : ((a : Int) * (modInv a m : Int)) % (m : Int) = (1 : Int) % (m : Int) := by
      have h1 : (modInv a m : Int) % (m : Int) = (egcd a m).1 % (m : Int) := by
        rw [hinv_eq, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero,
            Int.emod_emod, Int.emod_emod]
      calc ((a : Int) * (modInv a m : Int)) % (m : Int)
          = (((a : Int) % (m : Int)) * ((modInv a m : Int) % (m : Int))) % (m : Int) :=
              Int.mul_emod _ _ _
        _ = (((a : Int) % (m : Int)) * ((egcd a m).1 % (m : Int))) % (m : Int) := by rw [h1]
        _ = ((a : Int) * (egcd a m).1) % (m : Int) := (Int.mul_emod _ _ _).symm
        _ = ((egcd a m).1 * (a : Int) + (egcd a m).2 * (m : Int)) % (m : Int) := by
              rw [Int.mul_comm (a : Int) (egcd a m).1, Int.add_mul_emod_self_right]
        _ = (1 : Int) % (m : Int) := by rw [hbez]; rfl
    have hnat : ((a * modInv a m % m : Nat) : Int) = ((1 % m : Nat) : Int) := by
      simpa [Int.natCast_emod, Int.natCast_mul] using hcong
    have hmod : (a * modInv a m) % m = 1 % m := Int.ofNat.inj hnat
    rw [hmod, Nat.mod_eq_of_lt hm]

/-- Main Theorem 2a (Modular Inverse Existence):
    For `m > 1`, `a` has a modular inverse mod `m` iff `Nat.gcd a m = 1`. -/
theorem modInv_exists_iff {a m : Nat} (hm : 1 < m) :
    (∃ x, x < m ∧ (a * x) % m = 1) ↔ Nat.gcd a m = 1 := by
  constructor
  · rintro ⟨x, _, hax⟩
    have hd1 : Nat.gcd a m ∣ a * x := Nat.dvd_trans (Nat.gcd_dvd_left a m) ⟨x, rfl⟩
    have hd2 : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
    have hd3 : Nat.gcd a m ∣ (a * x) % m := by
      have hdiv := Nat.div_add_mod (a * x) m
      have hmul : Nat.gcd a m ∣ m * ((a * x) / m) := Nat.dvd_trans hd2 ⟨_, rfl⟩
      have heq : (a * x) % m = a * x - m * ((a * x) / m) := by omega
      rw [heq]
      exact Nat.dvd_sub hd1 hmul
    rw [hax] at hd3
    exact Nat.dvd_one.mp hd3
  · intro hcop
    exact ⟨modInv a m, modInv_spec hm hcop⟩

/-- Main Theorem 2b (Modular Inverse Uniqueness):
    Any two modular inverses of `a` in `[0, m)` are equal. -/
theorem modInv_unique {a x y m : Nat} (hx : x < m) (hy : y < m)
    (hax : (a * x) % m = 1) (hay : (a * y) % m = 1) : x = y := by
  have hm : 1 < m := by
    by_cases h1 : m ≤ 1
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · omega
      · omega
    · omega
  have hcop : Nat.gcd a m = 1 := (modInv_exists_iff hm).mp ⟨x, hx, hax⟩
  have hmod : x % m = y % m := coprime_mod_cancel hcop (hax.trans hay.symm)
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod

/-! ### Coprimes list, Euler's totient, and multiplication-by-`a` bijection -/

/-- List of all integers `1 ≤ k < m` coprime to `m`. -/
def coprimes (m : Nat) : List Nat :=
  (List.range m).filter (fun k => decide (1 ≤ k ∧ Nat.gcd k m = 1))

/-- Euler's totient function `φ(m) = |{1 ≤ k < m | gcd(k, m) = 1}|`. -/
def totient (m : Nat) : Nat :=
  (coprimes m).length

/-- Product of all elements in a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Multiplication-by-`a` map modulo `m` on `coprimes m`. -/
def mulMap (a m : Nat) : List Nat :=
  (coprimes m).map (fun k => (a * k) % m)

private theorem mem_coprimes {m k : Nat} :
    k ∈ coprimes m ↔ 1 ≤ k ∧ k < m ∧ Nat.gcd k m = 1 := by
  unfold coprimes
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hk, h1, hcop⟩; exact ⟨h1, hk, hcop⟩
  · rintro ⟨h1, hk, hcop⟩; exact ⟨hk, h1, hcop⟩

private theorem nodup_coprimes (m : Nat) : (coprimes m).Nodup :=
  (List.nodup_range).filter _

private theorem listProd_append (l₁ l₂ : List Nat) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

private theorem listProd_map_mul_mod (a m : Nat) (l : List Nat) :
    listProd (l.map (fun k => (a * k) % m)) % m = (a ^ l.length * listProd l) % m := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.map_cons, listProd, List.length_cons]
    calc ((a * x) % m * listProd (xs.map fun k => (a * k) % m)) % m
        = ((a * x) % m % m * (listProd (xs.map fun k => (a * k) % m) % m)) % m :=
            Nat.mul_mod _ _ _
      _ = ((a * x) % m * ((a ^ xs.length * listProd xs) % m)) % m := by
            rw [Nat.mod_mod, ih]
      _ = (a * x * (a ^ xs.length * listProd xs)) % m := (Nat.mul_mod _ _ _).symm
      _ = (a ^ (xs.length + 1) * (x * listProd xs)) % m := by
            congr 1
            rw [Nat.pow_succ]
            calc a * x * (a ^ xs.length * listProd xs)
                = a * (x * (a ^ xs.length * listProd xs)) := Nat.mul_assoc _ _ _
              _ = a * (a ^ xs.length * (x * listProd xs)) := by
                    rw [Nat.mul_left_comm x (a ^ xs.length) (listProd xs)]
              _ = a * a ^ xs.length * (x * listProd xs) := (Nat.mul_assoc _ _ _).symm
              _ = a ^ xs.length * a * (x * listProd xs) := by rw [Nat.mul_comm a (a ^ xs.length)]

private theorem listProd_eq_of_nodup_subset :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → l₂.Nodup → l₁.length = l₂.length →
      (∀ x, x ∈ l₁ → x ∈ l₂) → listProd l₁ = listProd l₂
  | [], l₂, _, _, hlen, _ => by
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | x :: xs, l₂, hnd1, hnd2, hlen, hsub => by
    have hx_in : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have ⟨pre, post, hl2⟩ := List.append_of_mem hx_in
    subst hl2
    have hnd1' := List.nodup_cons.mp hnd1
    have hx_not_xs : x ∉ xs := hnd1'.1
    have hxs_nd : xs.Nodup := hnd1'.2
    have hnd2' : (pre ++ post).Nodup := by
      have h1 : (pre ++ x :: post).Nodup := hnd2
      rw [List.nodup_append] at h1 ⊢
      rcases h1 with ⟨hp, hxp, hdisj⟩
      have hxp' := List.nodup_cons.mp hxp
      refine ⟨hp, hxp'.2, ?_⟩
      intro a ha b hb
      exact hdisj a ha b (List.mem_cons_of_mem x hb)
    have hlen' : xs.length = (pre ++ post).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    have hsub' : ∀ y, y ∈ xs → y ∈ pre ++ post := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      have hy2 : y ∈ pre ++ x :: post := hsub y (List.mem_cons_of_mem x hy)
      simp only [List.mem_append, List.mem_cons] at hy2 ⊢
      rcases hy2 with h1 | h2 | h3
      · exact Or.inl h1
      · exact absurd h2 hne
      · exact Or.inr h3
    have ih := listProd_eq_of_nodup_subset hxs_nd hnd2' hlen' hsub'
    simp only [listProd, listProd_append] at ih ⊢
    rw [ih, Nat.mul_left_comm]

private theorem gcd_mod_eq {x m : Nat} : Nat.gcd (x % m) m = Nat.gcd x m := by
  rw [← Nat.gcd_rec m x, Nat.gcd_comm]

private theorem nodup_map_mul_mod {a m : Nat} (hcop : Nat.gcd a m = 1)
    {l : List Nat} (hnd : l.Nodup) (hlt : ∀ k ∈ l, k < m) :
    (l.map (fun k => (a * k) % m)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs_nd (fun k hk => hlt k (List.mem_cons_of_mem x hk))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy : y % m = x % m := coprime_mod_cancel hcop heq
    rw [Nat.mod_eq_of_lt (hlt y (List.mem_cons_of_mem x hy)),
        Nat.mod_eq_of_lt (hlt x (List.mem_cons_self ..))] at hxy
    exact hx_not (hxy ▸ hy)

/-- Multiplication by `a` (coprime to `m`) maps `coprimes m` bijectively onto itself. -/
theorem mulMap_bijection_spec {a m : Nat} (hm : 1 < m) (hcop : Nat.gcd a m = 1) :
    (mulMap a m).Nodup ∧ (mulMap a m).length = (coprimes m).length ∧
      ∀ y, y ∈ mulMap a m → y ∈ coprimes m := by
  refine ⟨nodup_map_mul_mod hcop (nodup_coprimes m) (fun k hk => (mem_coprimes.mp hk).2.1),
          by simp [mulMap], ?_⟩
  intro y hy
  unfold mulMap at hy
  rw [List.mem_map] at hy
  rcases hy with ⟨k, hk, rfl⟩
  rw [mem_coprimes] at hk ⊢
  have hgc : Nat.gcd ((a * k) % m) m = 1 := by
    rw [gcd_mod_eq]
    exact coprime_mul_left hcop hk.2.2
  have hne0 : (a * k) % m ≠ 0 := by
    intro h0
    rw [h0, Nat.gcd_zero_left] at hgc
    omega
  exact ⟨by omega, Nat.mod_lt _ (by omega), hgc⟩

private theorem coprime_listProd {m : Nat} :
    ∀ {l : List Nat}, (∀ k ∈ l, Nat.gcd k m = 1) → Nat.gcd (listProd l) m = 1
  | [], _ => Nat.gcd_one_left m
  | x :: xs, hall => by
    simp only [listProd]
    exact coprime_mul_left (hall x (List.mem_cons_self ..))
      (coprime_listProd (fun k hk => hall k (List.mem_cons_of_mem x hk)))

/-- Main Theorem 1 (Euler's Totient Theorem):
    For `m > 1` and `Nat.gcd a m = 1`, `a ^ (totient m) % m = 1`. -/
theorem euler_totient_theorem {a m : Nat} (hm : 1 < m) (hcop : Nat.gcd a m = 1) :
    a ^ (totient m) % m = 1 := by
  have ⟨hnd_map, hlen, hsub⟩ := mulMap_bijection_spec hm hcop
  have hprod_eq : listProd (mulMap a m) = listProd (coprimes m) :=
    listProd_eq_of_nodup_subset hnd_map (nodup_coprimes m) hlen hsub
  have hmod : (a ^ totient m * listProd (coprimes m)) % m = listProd (coprimes m) % m := by
    unfold totient
    rw [← listProd_map_mul_mod a m (coprimes m)]
    exact congrArg (· % m) hprod_eq
  have hcopP : Nat.gcd (listProd (coprimes m)) m = 1 :=
    coprime_listProd (fun k hk => (mem_coprimes.mp hk).2.2)
  have hmod' : (listProd (coprimes m) * a ^ totient m) % m = (listProd (coprimes m) * 1) % m := by
    rw [Nat.mul_comm _ (a ^ totient m), Nat.mul_one]
    exact hmod
  have hres := coprime_mod_cancel hcopP hmod'
  rw [Nat.mod_eq_of_lt hm] at hres
  exact hres

/-! ### RSA Round-Trip Core via Euler's Totient Theorem and CRT -/

private theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd a p = 1 := by
  rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ Nat.gcd_dvd_left a p) hnd

private theorem totient_prime {p : Nat} (hp : IsPrime p) : totient p = p - 1 := by
  unfold totient coprimes
  have hfilt : (List.range p).filter (fun k => decide (1 ≤ k ∧ Nat.gcd k p = 1)) =
      (List.range p).filter (fun k => decide (1 ≤ k)) := by
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    by_cases h1 : 1 ≤ k
    · have hnd : ¬(p ∣ k) := by
        rintro ⟨t, ht⟩
        by_cases ht0 : t = 0
        · rw [ht0, Nat.mul_zero] at ht; omega
        · have : p * 1 ≤ p * t := Nat.mul_le_mul_left p (by omega)
          omega
      have hcop := prime_coprime_of_not_dvd hp hnd
      simp [h1, hcop]
    · simp [h1]
  rw [hfilt]
  have hlen : ∀ n, ((List.range n).filter (fun k => decide (1 ≤ k))).length = n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have h1 : 1 ≤ m := by omega
        simp [h1]
  exact hlen p

private theorem pow_mod_eq_one_of_mod_eq_one {a m k : Nat} (hm : 1 < m) (h : a % m = 1) :
    (a ^ k) % m = 1 := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h, Nat.one_mul, Nat.mod_eq_of_lt hm]

private theorem rsa_mod_prime {p m x e d : Nat} (hp : IsPrime p)
    (hed : (e * d) % ((p - 1) * m) = 1) :
    ((x ^ e) ^ d) % p = x % p := by
  have hp1 : 1 < p := by have := hp.1; omega
  rw [← Nat.pow_mul]
  have hdiv : e * d = ((p - 1) * m) * ((e * d) / ((p - 1) * m)) + 1 := by
    have h := Nat.div_add_mod (e * d) ((p - 1) * m)
    omega
  let q := (e * d) / ((p - 1) * m)
  by_cases hdvd : p ∣ x
  · have hxmod : x % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hpow : x ^ (e * d) = x * x ^ (e * d - 1) := by
      calc x ^ (e * d)
          = x ^ ((e * d - 1) + 1) := congrArg (x ^ ·) (by omega)
        _ = x ^ (e * d - 1) * x := Nat.pow_succ x (e * d - 1)
        _ = x * x ^ (e * d - 1) := Nat.mul_comm _ _
    rw [hpow, Nat.mul_mod, hxmod, Nat.zero_mul, Nat.zero_mod]
  · have hcop : Nat.gcd x p = 1 := prime_coprime_of_not_dvd hp hdvd
    have hfermat : x ^ (p - 1) % p = 1 := by
      rw [← totient_prime hp]
      exact euler_totient_theorem hp1 hcop
    have hpow : x ^ (e * d) = (x ^ (p - 1)) ^ (m * q) * x := by
      rw [hdiv, Nat.pow_add, Nat.pow_one, ← Nat.pow_mul, Nat.mul_assoc]
    rw [hpow, Nat.mul_mod, pow_mod_eq_one_of_mod_eq_one hp1 hfermat, Nat.one_mul, Nat.mod_mod]

private theorem crt_mod_eq {a b p q : Nat} (hcop : Nat.gcd p q = 1)
    (hp : a % p = b % p) (hq : a % q = b % q) :
    a % (p * q) = b % (p * q) := by
  have hsub : ∀ u v, v ≤ u → u % p = v % p → u % q = v % q → u % (p * q) = v % (p * q) := by
    intro u v hvu hup huq
    have hdp : p ∣ u - v := by
      have h1 := Nat.div_add_mod u p
      have h2 := Nat.div_add_mod v p
      refine ⟨u / p - v / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdq : q ∣ u - v := by
      have h1 := Nat.div_add_mod u q
      have h2 := Nat.div_add_mod v q
      refine ⟨u / q - v / q, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases hdp with ⟨k, hk⟩
    have hqk : q ∣ k := coprime_dvd_of_dvd_mul hcop (hk ▸ hdq)
    rcases hqk with ⟨t, ht⟩
    have huv : u = v + (p * q) * t := by
      have : u - v = p * q * t := by rw [hk, ht, Nat.mul_assoc]
      omega
    rw [huv, Nat.add_mul_mod_self_left]
  by_cases hab : b ≤ a
  · exact hsub a b hab hp hq
  · exact (hsub b a (by omega) hp.symm hq.symm).symm

/-- Main Theorem 3 (RSA Round-Trip Core):
    For distinct primes `p, q` and `e * d ≡ 1 (mod (p - 1) * (q - 1))`,
    `(x ^ e) ^ d % (p * q) = x % (p * q)` for ALL `x : Nat` (including when `p ∣ x` or `q ∣ x`). -/
theorem rsa_roundtrip {p q e d x : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (hed : (e * d) % ((p - 1) * (q - 1)) = 1) :
    ((x ^ e) ^ d) % (p * q) = x % (p * q) := by
  have hcop : Nat.gcd p q = 1 := by
    apply prime_coprime_of_not_dvd hq
    intro hdvd
    rcases hp.2 q hdvd with h1 | h2
    · have := hq.1; omega
    · exact hne h2.symm
  have hmp : ((x ^ e) ^ d) % p = x % p := rsa_mod_prime hp hed
  have hed' : (e * d) % ((q - 1) * (p - 1)) = 1 := by rwa [Nat.mul_comm (p - 1) (q - 1)] at hed
  have hmq : ((x ^ e) ^ d) % q = x % q := rsa_mod_prime hq hed'
  exact crt_mod_eq hcop hmp hmq

#print axioms euler_totient_theorem
#print axioms modInv_spec
#print axioms modInv_exists_iff
#print axioms modInv_unique
#print axioms rsa_roundtrip

end Algorithms.EulerTotientRsa
