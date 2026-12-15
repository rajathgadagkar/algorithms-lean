/-
  Theorem 84: Lowest Common Ancestor (LCA) & Binary Lifting Jump Pointers
              (Bender–Farach-Colton 2000)

  Pure Lean 4 formalization with zero external dependencies (zero imports).

  Main results:
  1. `up_eq_iterParent`: Binary lifting jump table satisfies `up T k v = parent^[2^k] v`.
  2. `liftBy_eq_iterParent` & `liftJumps_le_bitLength`: Arbitrary ancestor lift
     computes `liftBy T d v = parent^[d] v` in at most `bitLength d` jumps.
  3. `lcaLift_isLCA`: The binary-lifting LCA algorithm `lcaLift T u v` satisfies
     `IsLCA T (lcaLift T u v) u v` (and is uniquely determined).
-/

namespace Algorithms.LCABinaryLifting

/-! ### 1. Rooted Trees on `Fin n` and Iterated Parent -/

structure RootedTree (n : Nat) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → Nat
  parent_root : parent root = root
  depth_root : depth root = 0
  depth_parent : ∀ v : Fin n, v ≠ root → depth (parent v) + 1 = depth v

/-- `k`-fold application of `T.parent`, i.e., `parent^[k] v`. -/
def iterParent {n : Nat} (T : RootedTree n) : Nat → Fin n → Fin n
  | 0, v => v
  | k + 1, v => T.parent (iterParent T k v)

theorem iterParent_zero {n : Nat} (T : RootedTree n) (v : Fin n) :
    iterParent T 0 v = v := rfl

theorem iterParent_succ {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin n) :
    iterParent T (k + 1) v = T.parent (iterParent T k v) := rfl

theorem iterParent_succ_right {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin n) :
    iterParent T (k + 1) v = iterParent T k (T.parent v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterParent_succ, ih, ← iterParent_succ]

theorem iterParent_add {n : Nat} (T : RootedTree n) (a b : Nat) (v : Fin n) :
    iterParent T (a + b) v = iterParent T a (iterParent T b v) := by
  induction a with
  | zero => simp [iterParent]
  | succ a ih =>
    rw [Nat.succ_add, iterParent_succ, iterParent_succ, ih]

theorem iterParent_root {n : Nat} (T : RootedTree n) (k : Nat) :
    iterParent T k T.root = T.root := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterParent, ih, T.parent_root]

theorem depth_eq_zero_iff {n : Nat} (T : RootedTree n) (v : Fin n) :
    T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    by_cases hv : v = T.root
    · exact hv
    · have := T.depth_parent v hv
      omega
  · intro h; subst h; exact T.depth_root

theorem depth_parent_eq_sub {n : Nat} (T : RootedTree n) (v : Fin n) :
    T.depth (T.parent v) = T.depth v - 1 := by
  by_cases hv : v = T.root
  · subst hv; rw [T.parent_root, T.depth_root]
  · have := T.depth_parent v hv
    omega

theorem depth_iterParent {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin n) :
    T.depth (iterParent T k v) = T.depth v - k := by
  induction k with
  | zero => simp [iterParent]
  | succ k ih =>
    rw [iterParent_succ, depth_parent_eq_sub, ih]
    omega

theorem iterParent_eq_root_of_ge {n : Nat} (T : RootedTree n) {k : Nat} {v : Fin n}
    (hk : T.depth v ≤ k) :
    iterParent T k v = T.root := by
  apply (depth_eq_zero_iff T _).mp
  rw [depth_iterParent]
  omega

/-! ### 2. Ancestor and Lowest Common Ancestor (LCA) Relations -/

/-- `a` is an ancestor of `v` if `a = parent^[k] v` for some `k : Nat`. -/
def IsAnc {n : Nat} (T : RootedTree n) (a v : Fin n) : Prop :=
  ∃ k : Nat, iterParent T k v = a

/-- `l` is the lowest common ancestor of `u` and `v` if `l` is a common ancestor of `u` and `v`
    and every common ancestor `c` of `u` and `v` is an ancestor of `l`. -/
def IsLCA {n : Nat} (T : RootedTree n) (l u v : Fin n) : Prop :=
  IsAnc T l u ∧ IsAnc T l v ∧ ∀ c : Fin n, IsAnc T c u → IsAnc T c v → IsAnc T c l

theorem IsAnc.refl {n : Nat} (T : RootedTree n) (v : Fin n) : IsAnc T v v :=
  ⟨0, rfl⟩

theorem IsAnc.parent {n : Nat} (T : RootedTree n) (v : Fin n) : IsAnc T (T.parent v) v :=
  ⟨1, rfl⟩

theorem IsAnc.of_iterParent {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin n) :
    IsAnc T (iterParent T k v) v :=
  ⟨k, rfl⟩

theorem IsAnc.trans {n : Nat} (T : RootedTree n) {a b c : Fin n}
    (hab : IsAnc T a b) (hbc : IsAnc T b c) : IsAnc T a c := by
  rcases hab with ⟨k₁, hk₁⟩
  rcases hbc with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, by rw [iterParent_add, hk₂, hk₁]⟩

theorem IsAnc.root {n : Nat} (T : RootedTree n) (v : Fin n) : IsAnc T T.root v :=
  ⟨T.depth v, iterParent_eq_root_of_ge T (Nat.le_refl _)⟩

theorem IsAnc.depth_le {n : Nat} (T : RootedTree n) {a v : Fin n}
    (h : IsAnc T a v) : T.depth a ≤ T.depth v := by
  rcases h with ⟨k, rfl⟩
  rw [depth_iterParent]
  omega

theorem IsAnc.eq_iterParent_sub {n : Nat} (T : RootedTree n) {a v : Fin n}
    (h : IsAnc T a v) : iterParent T (T.depth v - T.depth a) v = a := by
  rcases h with ⟨k, hk⟩
  by_cases ha : a = T.root
  · subst ha
    rw [T.depth_root, Nat.sub_zero]
    exact iterParent_eq_root_of_ge T (Nat.le_refl _)
  · have hda : T.depth a ≠ 0 := fun h0 => ha ((depth_eq_zero_iff T a).mp h0)
    have hdk : T.depth a = T.depth v - k := by
      rw [← hk, depth_iterParent]
    have hkeq : T.depth v - T.depth a = k := by omega
    rw [hkeq, hk]

theorem IsAnc.antisymm {n : Nat} (T : RootedTree n) {a b : Fin n}
    (hab : IsAnc T a b) (hba : IsAnc T b a) : a = b := by
  have hd1 := hab.depth_le
  have hd2 := hba.depth_le
  have hsub := hab.eq_iterParent_sub
  have h0 : T.depth b - T.depth a = 0 := by omega
  rw [h0, iterParent_zero] at hsub
  exact hsub.symm

theorem IsAnc.eq_of_depth_eq {n : Nat} (T : RootedTree n) {a b : Fin n}
    (hab : IsAnc T a b) (hdeq : T.depth a = T.depth b) : a = b := by
  have hsub := hab.eq_iterParent_sub
  have h0 : T.depth b - T.depth a = 0 := by omega
  rw [h0, iterParent_zero] at hsub
  exact hsub.symm

theorem IsAnc.of_anc_same_depth_le {n : Nat} (T : RootedTree n) {a b v : Fin n}
    (ha : IsAnc T a v) (hb : IsAnc T b v) (hd : T.depth a ≤ T.depth b) :
    IsAnc T a b := by
  have hdb : T.depth b ≤ T.depth v := hb.depth_le
  refine ⟨T.depth b - T.depth a, ?_⟩
  have hsum : (T.depth b - T.depth a) + (T.depth v - T.depth b) = T.depth v - T.depth a := by omega
  calc
    iterParent T (T.depth b - T.depth a) b
        = iterParent T (T.depth b - T.depth a) (iterParent T (T.depth v - T.depth b) v) := by
          rw [hb.eq_iterParent_sub]
    _ = iterParent T ((T.depth b - T.depth a) + (T.depth v - T.depth b)) v :=
          (iterParent_add T _ _ _).symm
    _ = iterParent T (T.depth v - T.depth a) v := by rw [hsum]
    _ = a := ha.eq_iterParent_sub

theorem IsLCA.unique {n : Nat} (T : RootedTree n) {l₁ l₂ u v : Fin n}
    (h₁ : IsLCA T l₁ u v) (h₂ : IsLCA T l₂ u v) : l₁ = l₂ :=
  IsAnc.antisymm T (h₂.2.2 l₁ h₁.1 h₁.2.1) (h₁.2.2 l₂ h₂.1 h₂.2.1)

/-! ### 3. Binary Lifting Jump Table `up` and Arbitrary Lift `liftBy` -/

/-- Binary lifting table: `up T k v` jumps `2^k` steps up from `v`. -/
def up {n : Nat} (T : RootedTree n) : Nat → Fin n → Fin n
  | 0, v => T.parent v
  | k + 1, v => up T k (up T k v)

/-- **Theorem 1 (Binary Lifting Power-of-Two Jump Identity):**
    For all `k : Nat` and `v : Fin n`, `up T k v = iterParent T (2 ^ k) v`. -/
theorem up_eq_iterParent {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin n) :
    up T k v = iterParent T (2 ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [up]
    rw [ih, ih, ← iterParent_add]
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]

/-- Binary bit-length of `d`: `0` for `d = 0`, and `⌊log₂ d⌋ + 1` for `d > 0`. -/
def bitLength : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + bitLength ((d + 1) / 2)

theorem lt_two_pow_bitLength (d : Nat) : d < 2 ^ bitLength d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simp [bitLength]
    | succ d =>
      simp only [bitLength]
      have hsub : (d + 1) / 2 < d + 1 := by omega
      have hih := ih ((d + 1) / 2) hsub
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Helper for binary lifting by `d * 2^k` steps starting at jump level `k`. -/
def liftByAux {n : Nat} (T : RootedTree n) (k : Nat) (d : Nat) (v : Fin n) : Fin n :=
  if h : d = 0 then v
  else
    let v' := if d % 2 = 1 then up T k v else v
    liftByAux T (k + 1) (d / 2) v'
termination_by d

/-- Lift vertex `v` up by `d` steps using binary decomposition of `d`. -/
def liftBy {n : Nat} (T : RootedTree n) (d : Nat) (v : Fin n) : Fin n :=
  liftByAux T 0 d v

/-- Number of binary-lifting table jumps performed by `liftBy T d v` (the popcount of `d`). -/
def liftJumps : Nat → Nat
  | 0 => 0
  | d + 1 => (if (d + 1) % 2 = 1 then 1 else 0) + liftJumps ((d + 1) / 2)

theorem liftByAux_eq_iterParent {n : Nat} (T : RootedTree n) (k d : Nat) (v : Fin n) :
    liftByAux T k d v = iterParent T (d * 2 ^ k) v := by
  induction d using Nat.strongRecOn generalizing k v with
  | ind d ih =>
    unfold liftByAux
    split
    · next h0 => subst h0; simp [iterParent]
    · next hne =>
      have hlt : d / 2 < d := by omega
      dsimp only
      rw [ih (d / 2) hlt (k + 1)]
      split
      · next hodd =>
        rw [up_eq_iterParent, ← iterParent_add]
        have hmul : d / 2 * 2 ^ (k + 1) + 2 ^ k = d * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]
          have hd : d / 2 * 2 + 1 = d := by omega
          calc
            d / 2 * 2 ^ k * 2 + 2 ^ k
                = (d / 2 * 2) * 2 ^ k + 1 * 2 ^ k := by
                  rw [Nat.mul_right_comm, Nat.one_mul]
            _ = (d / 2 * 2 + 1) * 2 ^ k := (Nat.add_mul _ _ _).symm
            _ = d * 2 ^ k := by rw [hd]
        rw [hmul]
      · next heven =>
        have hmul : d / 2 * 2 ^ (k + 1) = d * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
          have hd : d / 2 * 2 = d := by omega
          rw [hd]
        rw [hmul]

/-- **Theorem 2 (Arbitrary-Distance Binary Lifting Correctness & Jump Bound):**
    `liftBy T d v = iterParent T d v` and uses at most `bitLength d` jumps. -/
theorem liftBy_eq_iterParent {n : Nat} (T : RootedTree n) (d : Nat) (v : Fin n) :
    liftBy T d v = iterParent T d v := by
  unfold liftBy
  rw [liftByAux_eq_iterParent]
  simp

theorem liftJumps_le_bitLength (d : Nat) : liftJumps d ≤ bitLength d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simp [liftJumps, bitLength]
    | succ d =>
      simp only [liftJumps, bitLength]
      have hlt : (d + 1) / 2 < d + 1 := by omega
      have hih := ih ((d + 1) / 2) hlt
      split <;> omega

/-! ### 4. Binary Lifting LCA Algorithm and Correctness Proof -/

/-- Descending phase of binary lifting LCA: given `u ≠ v` at equal depth with
    `parent^[2^k] u = parent^[2^k] v`, jumps both pointers up whenever their
    `2^j`-ancestors differ, then returns `parent u`. -/
def lcaDescent {n : Nat} (T : RootedTree n) : Nat → Fin n → Fin n → Fin n
  | 0, u, _ => T.parent u
  | k + 1, u, v =>
    let u' := up T k u
    let v' := up T k v
    if u' ≠ v' then lcaDescent T k u' v'
    else lcaDescent T k u v

/-- Full binary-lifting LCA algorithm: equalize depths via `liftBy`, then descend via `lcaDescent`. -/
def lcaLift {n : Nat} (T : RootedTree n) (u v : Fin n) : Fin n :=
  let (u', v') :=
    if T.depth u < T.depth v then
      (u, liftBy T (T.depth v - T.depth u) v)
    else
      (liftBy T (T.depth u - T.depth v) u, v)
  if u' = v' then u'
  else lcaDescent T (bitLength (T.depth u')) u' v'

theorem lcaDescent_isLCA {n : Nat} (T : RootedTree n) (k : Nat) (u v : Fin n)
    (hdepth : T.depth u = T.depth v)
    (hne : u ≠ v)
    (hmeet : iterParent T (2 ^ k) u = iterParent T (2 ^ k) v) :
    IsLCA T (lcaDescent T k u v) u v := by
  induction k generalizing u v with
  | zero =>
    simp only [lcaDescent]
    have hpar : T.parent u = T.parent v := hmeet
    refine ⟨IsAnc.parent T u, hpar ▸ IsAnc.parent T v, ?_⟩
    intro c hcu hcv
    have hcu_ne : c ≠ u := by
      intro hceq
      subst hceq
      exact hne (IsAnc.eq_of_depth_eq T hcv hdepth)
    have hcd_lt : T.depth c < T.depth u := by
      have hle := hcu.depth_le
      by_cases heq : T.depth c = T.depth u
      · exact False.elim (hcu_ne (IsAnc.eq_of_depth_eq T hcu heq))
      · omega
    have hu_ne_root : u ≠ T.root := by
      intro hroot
      subst hroot
      rw [T.depth_root] at hcd_lt
      omega
    have hpar_depth : T.depth (T.parent u) + 1 = T.depth u := T.depth_parent u hu_ne_root
    exact IsAnc.of_anc_same_depth_le T hcu (IsAnc.parent T u) (by omega)
  | succ k ih =>
    simp only [lcaDescent]
    split
    · next hne' =>
      have hu'_eq : up T k u = iterParent T (2 ^ k) u := up_eq_iterParent T k u
      have hv'_eq : up T k v = iterParent T (2 ^ k) v := up_eq_iterParent T k v
      have hdepth' : T.depth (up T k u) = T.depth (up T k v) := by
        rw [hu'_eq, hv'_eq, depth_iterParent, depth_iterParent, hdepth]
      have hmeet' : iterParent T (2 ^ k) (up T k u) = iterParent T (2 ^ k) (up T k v) := by
        rw [hu'_eq, hv'_eq, ← iterParent_add, ← iterParent_add]
        have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        rw [hpow]
        exact hmeet
      have hlca' := ih (up T k u) (up T k v) hdepth' hne' hmeet'
      have hu'_anc : IsAnc T (up T k u) u := hu'_eq ▸ IsAnc.of_iterParent T (2 ^ k) u
      have hv'_anc : IsAnc T (up T k v) v := hv'_eq ▸ IsAnc.of_iterParent T (2 ^ k) v
      refine ⟨IsAnc.trans T hlca'.1 hu'_anc, IsAnc.trans T hlca'.2.1 hv'_anc, ?_⟩
      intro c hcu hcv
      -- `c` must have depth ≤ `depth (up T k u)`, otherwise `up T k u = up T k v`.
      have hcd_le : T.depth c ≤ T.depth (up T k u) := by
        by_cases hgt : T.depth (up T k u) < T.depth c
        · exfalso
          have h1 : IsAnc T (up T k u) c :=
            IsAnc.of_anc_same_depth_le T hu'_anc hcu (by omega)
          have h2 : IsAnc T (up T k v) c :=
            IsAnc.of_anc_same_depth_le T hv'_anc hcv (by rw [← hdepth']; omega)
          have heq1 := h1.eq_iterParent_sub
          have heq2 := h2.eq_iterParent_sub
          rw [hdepth'] at heq1
          exact hne' (heq1.symm.trans heq2)
        · omega
      have hcu' : IsAnc T c (up T k u) :=
        IsAnc.of_anc_same_depth_le T hcu hu'_anc hcd_le
      have hcv' : IsAnc T c (up T k v) :=
        IsAnc.of_anc_same_depth_le T hcv hv'_anc (hdepth' ▸ hcd_le)
      exact hlca'.2.2 c hcu' hcv'
    · next heq' =>
      have heq_uv : up T k u = up T k v := Classical.byContradiction heq'
      have hmeet' : iterParent T (2 ^ k) u = iterParent T (2 ^ k) v := by
        rw [← up_eq_iterParent, ← up_eq_iterParent]
        exact heq_uv
      exact ih u v hdepth hne hmeet'

/-- **Theorem 3 (Binary Lifting LCA Correctness):**
    For any rooted tree `T` on `Fin n` and any two vertices `u, v : Fin n`,
    `lcaLift T u v` is the exact Lowest Common Ancestor of `u` and `v`. -/
theorem lcaLift_isLCA {n : Nat} (T : RootedTree n) (u v : Fin n) :
    IsLCA T (lcaLift T u v) u v := by
  unfold lcaLift
  by_cases hlt : T.depth u < T.depth v
  · simp only [hlt, ↓reduceIte]
    let v' := liftBy T (T.depth v - T.depth u) v
    have hv'_eq : v' = iterParent T (T.depth v - T.depth u) v := liftBy_eq_iterParent T _ v
    have hv'_anc : IsAnc T v' v := hv'_eq ▸ IsAnc.of_iterParent T _ v
    have hdepth : T.depth u = T.depth v' := by
      rw [hv'_eq, depth_iterParent]; omega
    have hcommon : ∀ c, IsAnc T c u → IsAnc T c v → IsAnc T c v' := fun c hcu hcv =>
      IsAnc.of_anc_same_depth_le T hcv hv'_anc (by rw [← hdepth]; exact hcu.depth_le)
    change IsLCA T (if u = v' then u else lcaDescent T (bitLength (T.depth u)) u v') u v
    split
    · next heq =>
      refine ⟨IsAnc.refl T u, heq ▸ hv'_anc, ?_⟩
      intro c hcu _
      exact hcu
    · next hne =>
      have hmeet : iterParent T (2 ^ bitLength (T.depth u)) u =
          iterParent T (2 ^ bitLength (T.depth u)) v' := by
        have hlt_pow : T.depth u < 2 ^ bitLength (T.depth u) := lt_two_pow_bitLength (T.depth u)
        rw [iterParent_eq_root_of_ge T (by omega), iterParent_eq_root_of_ge T (by rw [← hdepth]; omega)]
      have hlca' := lcaDescent_isLCA T (bitLength (T.depth u)) u v' hdepth hne hmeet
      exact ⟨hlca'.1, IsAnc.trans T hlca'.2.1 hv'_anc, fun c hcu hcv =>
        hlca'.2.2 c hcu (hcommon c hcu hcv)⟩
  · simp only [hlt, ↓reduceIte]
    let u' := liftBy T (T.depth u - T.depth v) u
    have hu'_eq : u' = iterParent T (T.depth u - T.depth v) u := liftBy_eq_iterParent T _ u
    have hu'_anc : IsAnc T u' u := hu'_eq ▸ IsAnc.of_iterParent T _ u
    have hdepth : T.depth u' = T.depth v := by
      rw [hu'_eq, depth_iterParent]; omega
    have hcommon : ∀ c, IsAnc T c u → IsAnc T c v → IsAnc T c u' := fun c hcu hcv =>
      IsAnc.of_anc_same_depth_le T hcu hu'_anc (by rw [hdepth]; exact hcv.depth_le)
    change IsLCA T (if u' = v then u' else lcaDescent T (bitLength (T.depth u')) u' v) u v
    split
    · next heq =>
      refine ⟨hu'_anc, heq ▸ IsAnc.refl T u', ?_⟩
      intro c hcu hcv
      exact hcommon c hcu hcv
    · next hne =>
      have hmeet : iterParent T (2 ^ bitLength (T.depth u')) u' =
          iterParent T (2 ^ bitLength (T.depth u')) v := by
        have hlt_pow : T.depth u' < 2 ^ bitLength (T.depth u') := lt_two_pow_bitLength (T.depth u')
        rw [iterParent_eq_root_of_ge T (by omega), iterParent_eq_root_of_ge T (by rw [← hdepth]; omega)]
      have hlca' := lcaDescent_isLCA T (bitLength (T.depth u')) u' v hdepth hne hmeet
      exact ⟨IsAnc.trans T hlca'.1 hu'_anc, hlca'.2.1, fun c hcu hcv =>
        hlca'.2.2 c (hcommon c hcu hcv) hcv⟩

end Algorithms.LCABinaryLifting

#print axioms Algorithms.LCABinaryLifting.up_eq_iterParent
#print axioms Algorithms.LCABinaryLifting.liftBy_eq_iterParent
#print axioms Algorithms.LCABinaryLifting.liftJumps_le_bitLength
#print axioms Algorithms.LCABinaryLifting.lcaLift_isLCA
