/-
  Theorem 39: Chinese Remainder Theorem & Constructive Reconstruction
  (Sunzi Suanjing ~3rd c. CE; Carl Friedrich Gauss, Disquisitiones Arithmeticae, 1801)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.ChineseRemainderTheorem

/-! ### Part 1: Extended Euclidean Algorithm & Bézout's Identity -/

/-- Extended Euclidean algorithm returning integer Bézout coefficients `(u, v)`
    satisfying `(a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int)`. -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then
    (1, 0)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (u', v') := extGcd b (a % b)
    (v', u' - ((a / b : Nat) : Int) * v')
termination_by b

private theorem nat_gcd_step (a b : Nat) : Nat.gcd a b = Nat.gcd b (a % b) := by
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]

/-- **Bézout's Identity:**
    For all `a, b : Nat`, `(a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int)`
    where `(u, v) = extGcd a b`. -/
theorem bezout_identity (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  rw [extGcd]
  split
  · next hb =>
    subst hb
    simp
  · next hb =>
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := bezout_identity b (a % b)
    rw [nat_gcd_step a b, ← ih]
    have hdiv : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
      have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      exact_mod_cast hnat
    have hmod : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
      omega
    dsimp only
    rw [hmod, Int.mul_sub, Int.sub_mul]
    have hassoc : (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
        (b : Int) * ((a / b : Nat) : Int) * (extGcd b (a % b)).2 := by
      rw [Int.mul_assoc]
    rw [hassoc]
    omega
termination_by b

/-- Bézout's identity specialized to coprime moduli (`Nat.gcd m₁ m₂ = 1`). -/
theorem bezout_coprime {m₁ m₂ : Nat} (hcop : Nat.gcd m₁ m₂ = 1) :
    (m₁ : Int) * (extGcd m₁ m₂).1 + (m₂ : Int) * (extGcd m₁ m₂).2 = 1 := by
  have h := bezout_identity m₁ m₂
  rw [hcop] at h
  exact h

/-! ### Helper Congruence Lemmas between `Nat` and `Int` -/

private theorem int_dvd_sub_of_mod_eq {x y m : Nat} (h : x % m = y % m) :
    (m : Int) ∣ ((x : Int) - (y : Int)) := by
  refine ⟨((x / m : Nat) : Int) - ((y / m : Nat) : Int), ?_⟩
  have hx : (m : Int) * ((x / m : Nat) : Int) + ((x % m : Nat) : Int) = (x : Int) := by
    exact_mod_cast Nat.div_add_mod x m
  have hy : (m : Int) * ((y / m : Nat) : Int) + ((y % m : Nat) : Int) = (y : Int) := by
    exact_mod_cast Nat.div_add_mod y m
  have hmod : ((x % m : Nat) : Int) = ((y % m : Nat) : Int) := by
    exact_mod_cast h
  rw [Int.mul_sub]
  omega

private theorem mod_eq_of_int_dvd_sub {x y m : Nat} (hdvd : (m : Int) ∣ ((x : Int) - (y : Int))) :
    x % m = y % m := by
  rcases hdvd with ⟨k, hk⟩
  have hxeq : (x : Int) = (y : Int) + (m : Int) * k := by omega
  have hmod : (x : Int) % (m : Int) = (y : Int) % (m : Int) := by
    rw [hxeq, Int.add_mul_emod_self_left]
  have hx' : (x : Int) % (m : Int) = ((x % m : Nat) : Int) := by
    exact_mod_cast rfl
  have hy' : (y : Int) % (m : Int) = ((y % m : Nat) : Int) := by
    exact_mod_cast rfl
  rw [hx', hy'] at hmod
  exact Int.ofNat.inj hmod

private theorem coprime_mul_right {a b c : Nat}
    (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have h1 := bezout_coprime hab
  have h2 := bezout_coprime hac
  let u₁ := (extGcd a b).1
  let v₁ := (extGcd a b).2
  let u₂ := (extGcd a c).1
  let v₂ := (extGcd a c).2
  have hcomb : (a : Int) * (u₁ * ((a : Int) * u₂ + (c : Int) * v₂) + (b : Int) * v₁ * u₂) +
      ((b * c : Nat) : Int) * (v₁ * v₂) = 1 := by
    have hmul : ((a : Int) * u₁ + (b : Int) * v₁) * ((a : Int) * u₂ + (c : Int) * v₂) = 1 := by
      change ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) *
          ((a : Int) * (extGcd a c).1 + (c : Int) * (extGcd a c).2) = 1
      rw [h1, h2]
      rfl
    have hbc : ((b * c : Nat) : Int) = (b : Int) * (c : Int) := Int.natCast_mul b c
    rw [hbc]
    rw [Int.add_mul] at hmul
    rw [Int.mul_add ((b : Int) * v₁)] at hmul
    rw [Int.mul_add]
    have t1 : (a : Int) * u₁ * ((a : Int) * u₂ + (c : Int) * v₂) =
        (a : Int) * (u₁ * ((a : Int) * u₂ + (c : Int) * v₂)) := by
      rw [Int.mul_assoc]
    have t2 : (b : Int) * v₁ * ((a : Int) * u₂) = (a : Int) * ((b : Int) * v₁ * u₂) := by
      calc
        (b : Int) * v₁ * ((a : Int) * u₂) = (b : Int) * v₁ * (a : Int) * u₂ := by
          rw [← Int.mul_assoc]
        _ = (a : Int) * ((b : Int) * v₁) * u₂ := by
          rw [Int.mul_comm ((b : Int) * v₁) (a : Int)]
        _ = (a : Int) * ((b : Int) * v₁ * u₂) := by
          rw [Int.mul_assoc]
    have t3 : (b : Int) * v₁ * ((c : Int) * v₂) = (b : Int) * (c : Int) * (v₁ * v₂) := by
      calc
        (b : Int) * v₁ * ((c : Int) * v₂) = (b : Int) * (v₁ * ((c : Int) * v₂)) := by
          rw [Int.mul_assoc]
        _ = (b : Int) * ((c : Int) * (v₁ * v₂)) := by
          rw [← Int.mul_assoc v₁ (c : Int) v₂, Int.mul_comm v₁ (c : Int), Int.mul_assoc (c : Int) v₁ v₂]
        _ = (b : Int) * (c : Int) * (v₁ * v₂) := by
          rw [← Int.mul_assoc]
    rw [t1, t2, t3] at hmul
    omega
  let g := Nat.gcd a (b * c)
  have hga : (g : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a (b * c))
  have hgbc : (g : Int) ∣ ((b * c : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a (b * c))
  have hg1 : (g : Int) ∣ 1 := by
    rw [← hcomb]
    exact Int.dvd_add (Int.dvd_trans hga (Int.dvd_mul_right _ _))
      (Int.dvd_trans hgbc (Int.dvd_mul_right _ _))
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)

/-! ### Part 2: Constructive Two-Modulus Chinese Remainder Theorem -/

/-- Constructive 2-modulus CRT solver returning the canonical solution in `[0, m₁ * m₂)`. -/
def crt2 (r₁ m₁ r₂ m₂ : Nat) : Nat :=
  let u := (extGcd m₁ m₂).1
  let v := (extGcd m₁ m₂).2
  let raw : Int := (r₁ : Int) * ((m₂ : Int) * v) + (r₂ : Int) * ((m₁ : Int) * u)
  (raw % ((m₁ * m₂ : Nat) : Int)).toNat

/-- Range bound: `crt2 r₁ m₁ r₂ m₂ < m₁ * m₂` whenever `m₁ > 0` and `m₂ > 0`. -/
theorem crt2_lt (r₁ m₁ r₂ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    crt2 r₁ m₁ r₂ m₂ < m₁ * m₂ := by
  unfold crt2
  dsimp only
  have hpos : (0 : Int) < ((m₁ * m₂ : Nat) : Int) := by
    exact_mod_cast Nat.mul_pos hm₁ hm₂
  let raw : Int := (r₁ : Int) * ((m₂ : Int) * (extGcd m₁ m₂).2) +
      (r₂ : Int) * ((m₁ : Int) * (extGcd m₁ m₂).1)
  change (raw % ((m₁ * m₂ : Nat) : Int)).toNat < m₁ * m₂
  have hlt : raw % ((m₁ * m₂ : Nat) : Int) < ((m₁ * m₂ : Nat) : Int) :=
    Int.emod_lt_of_pos raw hpos
  have hnn : 0 ≤ raw % ((m₁ * m₂ : Nat) : Int) :=
    Int.emod_nonneg raw (Int.ne_of_gt hpos)
  omega

/-- **Two-Modulus Chinese Remainder Theorem (Existence & Constructive Correctness):**
    For coprime positive moduli `m₁, m₂`, `x = crt2 r₁ m₁ r₂ m₂` satisfies
    `x % m₁ = r₁ % m₁` and `x % m₂ = r₂ % m₂`. -/
theorem crt2_spec (r₁ m₁ r₂ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.gcd m₁ m₂ = 1) :
    crt2 r₁ m₁ r₂ m₂ % m₁ = r₁ % m₁ ∧ crt2 r₁ m₁ r₂ m₂ % m₂ = r₂ % m₂ := by
  let u := (extGcd m₁ m₂).1
  let v := (extGcd m₁ m₂).2
  let raw : Int := (r₁ : Int) * ((m₂ : Int) * v) + (r₂ : Int) * ((m₁ : Int) * u)
  let M : Nat := m₁ * m₂
  have hMpos : (0 : Int) < (M : Int) := by exact_mod_cast Nat.mul_pos hm₁ hm₂
  have hnn : 0 ≤ raw % (M : Int) := Int.emod_nonneg raw (Int.ne_of_gt hMpos)
  have hcrt : (crt2 r₁ m₁ r₂ m₂ : Int) = raw % (M : Int) := by
    unfold crt2
    exact Int.toNat_of_nonneg hnn
  have hmodM : (M : Int) ∣ (raw - (crt2 r₁ m₁ r₂ m₂ : Int)) := by
    rw [hcrt]
    refine ⟨raw / (M : Int), ?_⟩
    have hdiv : raw % (M : Int) = raw - (M : Int) * (raw / (M : Int)) := Int.emod_def raw (M : Int)
    omega
  have hbez : (m₁ : Int) * u + (m₂ : Int) * v = 1 := bezout_coprime hcop
  have hraw1 : (m₁ : Int) ∣ (raw - (r₁ : Int)) := by
    refine ⟨u * ((r₂ : Int) - (r₁ : Int)), ?_⟩
    have hv : (m₂ : Int) * v = 1 - (m₁ : Int) * u := by omega
    show (r₁ : Int) * ((m₂ : Int) * v) + (r₂ : Int) * ((m₁ : Int) * u) - (r₁ : Int) =
      (m₁ : Int) * (u * ((r₂ : Int) - (r₁ : Int)))
    rw [hv, Int.mul_sub, Int.mul_one, Int.mul_sub]
    have h1 : (r₁ : Int) * ((m₁ : Int) * u) = (m₁ : Int) * (u * (r₁ : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r₁ : Int) (m₁ : Int), Int.mul_assoc, Int.mul_comm (r₁ : Int) u]
    have h2 : (r₂ : Int) * ((m₁ : Int) * u) = (m₁ : Int) * (u * (r₂ : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r₂ : Int) (m₁ : Int), Int.mul_assoc, Int.mul_comm (r₂ : Int) u]
    rw [h1, h2, Int.mul_sub]
    omega
  have hraw2 : (m₂ : Int) ∣ (raw - (r₂ : Int)) := by
    refine ⟨v * ((r₁ : Int) - (r₂ : Int)), ?_⟩
    have hu : (m₁ : Int) * u = 1 - (m₂ : Int) * v := by omega
    show (r₁ : Int) * ((m₂ : Int) * v) + (r₂ : Int) * ((m₁ : Int) * u) - (r₂ : Int) =
      (m₂ : Int) * (v * ((r₁ : Int) - (r₂ : Int)))
    rw [hu, Int.mul_sub, Int.mul_one, Int.mul_sub]
    have h1 : (r₁ : Int) * ((m₂ : Int) * v) = (m₂ : Int) * (v * (r₁ : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r₁ : Int) (m₂ : Int), Int.mul_assoc, Int.mul_comm (r₁ : Int) v]
    have h2 : (r₂ : Int) * ((m₂ : Int) * v) = (m₂ : Int) * (v * (r₂ : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r₂ : Int) (m₂ : Int), Int.mul_assoc, Int.mul_comm (r₂ : Int) v]
    rw [h1, h2, Int.mul_sub]
    omega
  have hm₁M : (m₁ : Int) ∣ (M : Int) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right m₁ m₂)
  have hm₂M : (m₂ : Int) ∣ (M : Int) := Int.ofNat_dvd.mpr (Nat.dvd_mul_left m₂ m₁)
  have hdvd1 : (m₁ : Int) ∣ ((crt2 r₁ m₁ r₂ m₂ : Int) - (r₁ : Int)) := by
    have hsub := Int.dvd_sub hraw1 (Int.dvd_trans hm₁M hmodM)
    have heq : (raw - (r₁ : Int)) - (raw - (crt2 r₁ m₁ r₂ m₂ : Int)) =
        (crt2 r₁ m₁ r₂ m₂ : Int) - (r₁ : Int) := by omega
    exact heq ▸ hsub
  have hdvd2 : (m₂ : Int) ∣ ((crt2 r₁ m₁ r₂ m₂ : Int) - (r₂ : Int)) := by
    have hsub := Int.dvd_sub hraw2 (Int.dvd_trans hm₂M hmodM)
    have heq : (raw - (r₂ : Int)) - (raw - (crt2 r₁ m₁ r₂ m₂ : Int)) =
        (crt2 r₁ m₁ r₂ m₂ : Int) - (r₂ : Int) := by omega
    exact heq ▸ hsub
  exact ⟨mod_eq_of_int_dvd_sub hdvd1, mod_eq_of_int_dvd_sub hdvd2⟩

/-- **Uniqueness Modulo `m₁ * m₂`:**
    If `Nat.gcd m₁ m₂ = 1`, `x % m₁ = y % m₁`, and `x % m₂ = y % m₂`,
    then `x % (m₁ * m₂) = y % (m₁ * m₂)`. -/
theorem crt2_unique {m₁ m₂ x y : Nat} (hcop : Nat.gcd m₁ m₂ = 1)
    (h₁ : x % m₁ = y % m₁) (h₂ : x % m₂ = y % m₂) :
    x % (m₁ * m₂) = y % (m₁ * m₂) := by
  have hd₁ : (m₁ : Int) ∣ ((x : Int) - (y : Int)) := int_dvd_sub_of_mod_eq h₁
  have hd₂ : (m₂ : Int) ∣ ((x : Int) - (y : Int)) := int_dvd_sub_of_mod_eq h₂
  rcases hd₁ with ⟨k₁, hk₁⟩
  rcases hd₂ with ⟨k₂, hk₂⟩
  have hbez := bezout_coprime hcop
  let u := (extGcd m₁ m₂).1
  let v := (extGcd m₁ m₂).2
  have hdvd : ((m₁ * m₂ : Nat) : Int) ∣ ((x : Int) - (y : Int)) := by
    refine ⟨k₂ * u + k₁ * v, ?_⟩
    have hbc : ((m₁ * m₂ : Nat) : Int) = (m₁ : Int) * (m₂ : Int) := Int.natCast_mul m₁ m₂
    rw [hbc]
    calc
      (x : Int) - (y : Int) = ((x : Int) - (y : Int)) * 1 := (Int.mul_one _).symm
      _ = ((x : Int) - (y : Int)) * ((m₁ : Int) * u + (m₂ : Int) * v) := by rw [hbez]
      _ = ((x : Int) - (y : Int)) * ((m₁ : Int) * u) +
          ((x : Int) - (y : Int)) * ((m₂ : Int) * v) := Int.mul_add _ _ _
      _ = ((m₂ : Int) * k₂) * ((m₁ : Int) * u) + ((m₁ : Int) * k₁) * ((m₂ : Int) * v) := by
        congr 1
        · rw [hk₂]
        · rw [hk₁]
      _ = (m₁ : Int) * (m₂ : Int) * (k₂ * u) + (m₁ : Int) * (m₂ : Int) * (k₁ * v) := by
        have t1 : (m₂ : Int) * k₂ * ((m₁ : Int) * u) = (m₁ : Int) * (m₂ : Int) * (k₂ * u) := by
          calc
            (m₂ : Int) * k₂ * ((m₁ : Int) * u) = (m₂ : Int) * (k₂ * ((m₁ : Int) * u)) := by
              rw [Int.mul_assoc]
            _ = (m₂ : Int) * ((m₁ : Int) * (k₂ * u)) := by
              rw [← Int.mul_assoc k₂ (m₁ : Int) u, Int.mul_comm k₂ (m₁ : Int), Int.mul_assoc (m₁ : Int) k₂ u]
            _ = (m₁ : Int) * (m₂ : Int) * (k₂ * u) := by
              rw [← Int.mul_assoc, Int.mul_comm (m₂ : Int) (m₁ : Int)]
        have t2 : (m₁ : Int) * k₁ * ((m₂ : Int) * v) = (m₁ : Int) * (m₂ : Int) * (k₁ * v) := by
          calc
            (m₁ : Int) * k₁ * ((m₂ : Int) * v) = (m₁ : Int) * (k₁ * ((m₂ : Int) * v)) := by
              rw [Int.mul_assoc]
            _ = (m₁ : Int) * ((m₂ : Int) * (k₁ * v)) := by
              rw [← Int.mul_assoc k₁ (m₂ : Int) v, Int.mul_comm k₁ (m₂ : Int), Int.mul_assoc (m₂ : Int) k₁ v]
            _ = (m₁ : Int) * (m₂ : Int) * (k₁ * v) := by
              rw [← Int.mul_assoc]
        rw [t1, t2]
      _ = (m₁ : Int) * (m₂ : Int) * (k₂ * u + k₁ * v) := (Int.mul_add _ _ _).symm
  exact mod_eq_of_int_dvd_sub hdvd

/-! ### Part 3: General Pairwise-Coprime Chinese Remainder Theorem (`crtList`) -/

/-- Product of all moduli in a congruence system `[(r₁, m₁), ..., (rₖ, mₖ)]`. -/
def prodMod : List (Nat × Nat) → Nat
  | [] => 1
  | (_, m) :: rest => m * prodMod rest

/-- Every modulus in the list is strictly positive. -/
def AllPos (cs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ cs, 0 < p.2

/-- Pairwise coprimality of all moduli in the list. -/
def PairwiseCoprime : List (Nat × Nat) → Prop
  | [] => True
  | (_, m) :: rest => (∀ p ∈ rest, Nat.gcd m p.2 = 1) ∧ PairwiseCoprime rest

/-- Constructive general CRT solver for an arbitrary list of congruences `[(rᵢ, mᵢ)]`. -/
def crtList : List (Nat × Nat) → Nat
  | [] => 0
  | (r, m) :: rest => crt2 r m (crtList rest) (prodMod rest)

private theorem prodMod_pos : ∀ cs, AllPos cs → 0 < prodMod cs
  | [], _ => Nat.zero_lt_one
  | (_, m) :: rest, hpos => by
    have hm : 0 < m := hpos _ (List.Mem.head rest)
    have hrest : AllPos rest := fun p hp => hpos p (List.Mem.tail _ hp)
    exact Nat.mul_pos hm (prodMod_pos rest hrest)

private theorem dvd_prodMod : ∀ {cs : List (Nat × Nat)} {p : Nat × Nat}, p ∈ cs → p.2 ∣ prodMod cs
  | [], _, h => nomatch h
  | (_, m) :: rest, _, List.Mem.head _ => Nat.dvd_mul_right m (prodMod rest)
  | (_, m) :: rest, _, List.Mem.tail _ hp =>
    Nat.dvd_trans (dvd_prodMod hp) (Nat.dvd_mul_left (prodMod rest) m)

private theorem gcd_prodMod_eq_one :
    ∀ {m : Nat} {rest : List (Nat × Nat)},
      (∀ p ∈ rest, Nat.gcd m p.2 = 1) → Nat.gcd m (prodMod rest) = 1
  | m, [], _ => Nat.gcd_one_right m
  | _, (_, m') :: rest, h => by
    have h1 : Nat.gcd _ m' = 1 := h _ (List.Mem.head rest)
    have h2 : Nat.gcd _ (prodMod rest) = 1 :=
      gcd_prodMod_eq_one (fun p hp => h p (List.Mem.tail _ hp))
    exact coprime_mul_right h1 h2

private theorem mod_eq_of_dvd {x y d M : Nat} (hdvd : d ∣ M) (h : x % M = y % M) :
    x % d = y % d := by
  rw [← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd y hdvd, h]

/-- Range bound: `crtList cs < prodMod cs` whenever all moduli are positive. -/
theorem crtList_lt : ∀ cs, AllPos cs → crtList cs < prodMod cs
  | [], _ => Nat.zero_lt_one
  | (r, m) :: rest, hpos => by
    have hm : 0 < m := hpos _ (List.Mem.head rest)
    have hrest : AllPos rest := fun p hp => hpos p (List.Mem.tail _ hp)
    exact crt2_lt r m (crtList rest) (prodMod rest) hm (prodMod_pos rest hrest)

/-- **General Pairwise-Coprime Chinese Remainder Theorem (Existence & Reconstruction):**
    If all moduli in `cs` are positive and pairwise coprime, then `crtList cs`
    simultaneously satisfies every congruence `(r, m) ∈ cs`. -/
theorem crtList_spec :
    ∀ cs, AllPos cs → PairwiseCoprime cs →
      ∀ p ∈ cs, crtList cs % p.2 = p.1 % p.2
  | [], _, _, _, h => nomatch h
  | (r, m) :: rest, hpos, ⟨hcop_head, hcop_rest⟩, p, hp => by
    have hm : 0 < m := hpos _ (List.Mem.head rest)
    have hrest_pos : AllPos rest := fun q hq => hpos q (List.Mem.tail _ hq)
    have hMpos : 0 < prodMod rest := prodMod_pos rest hrest_pos
    have hcopM : Nat.gcd m (prodMod rest) = 1 := gcd_prodMod_eq_one hcop_head
    have hcrt := crt2_spec r m (crtList rest) (prodMod rest) hm hMpos hcopM
    cases hp with
    | head =>
      exact hcrt.1
    | tail _ hpre =>
      have ih := crtList_spec rest hrest_pos hcop_rest p hpre
      have hdvd : p.2 ∣ prodMod rest := dvd_prodMod hpre
      have hmod := mod_eq_of_dvd hdvd hcrt.2
      exact hmod.trans ih

/-- **General Pairwise-Coprime Chinese Remainder Theorem (Uniqueness):**
    If all moduli in `cs` are pairwise coprime and `x, y` satisfy the same congruences
    for all `(r, m) ∈ cs`, then `x % prodMod cs = y % prodMod cs`. -/
theorem crtList_unique :
    ∀ cs, PairwiseCoprime cs →
      ∀ {x y : Nat}, (∀ p ∈ cs, x % p.2 = y % p.2) →
        x % prodMod cs = y % prodMod cs
  | [], _, x, y, _ => by
    simp [prodMod]
    omega
  | (_, m) :: rest, ⟨hcop_head, hcop_rest⟩, x, y, hcong => by
    have hhead : x % m = y % m := hcong _ (List.Mem.head rest)
    have htail : x % prodMod rest = y % prodMod rest :=
      crtList_unique rest hcop_rest (fun p hp => hcong p (List.Mem.tail _ hp))
    have hcopM : Nat.gcd m (prodMod rest) = 1 := gcd_prodMod_eq_one hcop_head
    exact crt2_unique hcopM hhead htail

end Algorithms.ChineseRemainderTheorem

#print axioms Algorithms.ChineseRemainderTheorem.bezout_identity
#print axioms Algorithms.ChineseRemainderTheorem.crt2_lt
#print axioms Algorithms.ChineseRemainderTheorem.crt2_spec
#print axioms Algorithms.ChineseRemainderTheorem.crt2_unique
#print axioms Algorithms.ChineseRemainderTheorem.crtList_lt
#print axioms Algorithms.ChineseRemainderTheorem.crtList_spec
#print axioms Algorithms.ChineseRemainderTheorem.crtList_unique
