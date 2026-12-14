/-
  Theorem 33: Disjoint-Set Union (Union-Find) — Equivalence Invariant & Union-by-Rank Height Bound
  (Galler–Fischer 1964, Tarjan 1975)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.UnionFindDisjointSets

/-- Parent-pointer forest with ranks on `Fin n`. -/
structure DSU (n : Nat) where
  parent : Fin n → Fin n
  rank : Fin n → Nat

/-- Initial disjoint-set forest of `n` singleton sets (each element is its own root with rank 0). -/
def init (n : Nat) : DSU n where
  parent := fun x => x
  rank := fun _ => 0

/-- `x` is a root iff `parent x = x`. -/
def IsRoot (d : DSU n) (x : Fin n) : Prop :=
  d.parent x = x

/-- Rank-monotonicity invariant: every non-root has strictly smaller rank than its parent. -/
def RankMono (d : DSU n) : Prop :=
  ∀ x : Fin n, d.parent x ≠ x → d.rank x < d.rank (d.parent x)

/-- Upper bound on ranks: every rank is strictly less than `n`. -/
def RankBounded (d : DSU n) : Prop :=
  ∀ x : Fin n, d.rank x < n

/-- Reflexive-transitive reachability along parent pointers (`y` is an ancestor of `x`). -/
inductive Reachable (d : DSU n) : Fin n → Fin n → Prop where
  | refl (x : Fin n) : Reachable d x x
  | step {x y : Fin n} : Reachable d (d.parent x) y → Reachable d x y

/-- Fuel-bounded root finding. -/
def findAux (d : DSU n) : Nat → Fin n → Fin n
  | 0, x => x
  | fuel + 1, x =>
      if d.parent x = x then x
      else findAux d fuel (d.parent x)

/-- Finds the root of `x`'s tree using fuel `n`. -/
def find (d : DSU n) (x : Fin n) : Fin n :=
  findAux d n x

/-- Two elements belong to the same set iff they share the same root. -/
def SameSet (d : DSU n) (x y : Fin n) : Prop :=
  find d x = find d y

/-- Decidable reachability check along parent pointers with fuel. -/
def reachesBool (d : DSU n) : Nat → Fin n → Fin n → Bool
  | 0, x, target => decide (x = target)
  | fuel + 1, x, target =>
      if x = target then true
      else if d.parent x = x then false
      else reachesBool d fuel (d.parent x) target

/-- Number of nodes in the subtree rooted at `u` (nodes reaching `u`). -/
def subtreeSize (d : DSU n) (u : Fin n) : Nat :=
  (List.finRange n).countP (fun x => reachesBool d n x u)

/-- Exponential subtree size invariant: every node of rank `r` has at least `2 ^ r` descendants. -/
def SubtreeBound (d : DSU n) : Prop :=
  ∀ u : Fin n, 2 ^ d.rank u ≤ subtreeSize d u

/-- Complete DSU invariant: rank monotonicity and exponential subtree size bound. -/
def Valid (d : DSU n) : Prop :=
  RankMono d ∧ SubtreeBound d

/-- Merges the sets containing `x` and `y` using union by rank. -/
def unionByRank (d : DSU n) (x y : Fin n) : DSU n :=
  let rx := find d x
  let ry := find d y
  if rx = ry then d
  else if d.rank rx < d.rank ry then
    { parent := fun z => if z = rx then ry else d.parent z
      rank := d.rank }
  else if d.rank ry < d.rank rx then
    { parent := fun z => if z = ry then rx else d.parent z
      rank := d.rank }
  else
    { parent := fun z => if z = ry then rx else d.parent z
      rank := fun z => if z = rx then d.rank rx + 1 else d.rank z }

/-! ### Part 1: Basic List Counting & Arithmetic Lemmas -/

theorem lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem countP_le_length {α : Type} (p : α → Bool) (l : List α) :
    l.countP p ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem countP_mono {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ x, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq : q a = true := h a hp
      rw [hq]; simp; omega

theorem countP_disjoint_add {α : Type} {p q r : α → Bool} (l : List α)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true))
    (hp : ∀ x, p x = true → r x = true)
    (hq : ∀ x, q x = true → r x = true) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hpa : p a <;> cases hqa : q a
    · cases r a <;> simp <;> omega
    · rw [hq a hqa]; simp; omega
    · rw [hp a hpa]; simp; omega
    · exact absurd ⟨hpa, hqa⟩ (hdisj a)

theorem countP_pos_of_mem {α : Type} {p : α → Bool} {l : List α} {a : α}
    (hmem : a ∈ l) (hp : p a = true) : 1 ≤ l.countP p := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | ht
    · rw [hp]; simp
    · have := ih ht
      cases p b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact this
      · simp only [↓reduceIte]; omega

theorem subtreeSize_le_n (d : DSU n) (u : Fin n) : subtreeSize d u ≤ n := by
  unfold subtreeSize
  have h := countP_le_length (fun x => reachesBool d n x u) (List.finRange n)
  rw [List.length_finRange] at h
  exact h

theorem valid_rankBounded {d : DSU n} (hd : Valid d) : RankBounded d := by
  intro x
  have h1 := lt_two_pow (d.rank x)
  have h2 := hd.2 x
  have h3 := subtreeSize_le_n d x
  omega

/-! ### Part 2: Reachability & `find` Correctness -/

theorem reachable_trans {d : DSU n} {x y z : Fin n}
    (hxy : Reachable d x y) (hyz : Reachable d y z) : Reachable d x z := by
  induction hxy with
  | refl _ => exact hyz
  | step _ ih => exact Reachable.step (ih hyz)

theorem reachable_of_isRoot {d : DSU n} {r y : Fin n}
    (hr : IsRoot d r) (hry : Reachable d r y) : y = r := by
  induction hry with
  | refl _ => rfl
  | @step x y _ ih =>
    have hpx : d.parent x = x := hr
    have h1 : y = d.parent x := ih (by rw [hpx]; exact hr)
    rw [h1, hpx]

theorem findAux_reachable (d : DSU n) (fuel : Nat) (x : Fin n) :
    Reachable d x (findAux d fuel x) := by
  induction fuel generalizing x with
  | zero => exact Reachable.refl x
  | succ fuel ih =>
    simp only [findAux]
    split
    · exact Reachable.refl x
    · exact Reachable.step (ih (d.parent x))

theorem findAux_isRoot {d : DSU n} (hm : RankMono d) (hb : RankBounded d)
    (fuel : Nat) (x : Fin n) (hfuel : n ≤ d.rank x + fuel) :
    IsRoot d (findAux d fuel x) := by
  induction fuel generalizing x with
  | zero =>
    have := hb x
    omega
  | succ fuel ih =>
    simp only [findAux]
    by_cases hroot : d.parent x = x
    · simp only [hroot, ↓reduceIte]; exact hroot
    · simp only [hroot, ↓reduceIte]
      have hlt := hm x hroot
      exact ih (d.parent x) (by omega)

theorem findAux_eq_of_reachable_root {d : DSU n} (hm : RankMono d) (hb : RankBounded d)
    {x r : Fin n} (hxr : Reachable d x r) (hr : IsRoot d r)
    (fuel : Nat) (hfuel : n ≤ d.rank x + fuel) :
    findAux d fuel x = r := by
  induction hxr generalizing fuel with
  | refl x =>
    cases fuel with
    | zero => have := hb x; omega
    | succ fuel =>
      have hx : d.parent x = x := hr
      simp [findAux, hx]
  | @step x y h ih =>
    cases fuel with
    | zero => have := hb x; omega
    | succ fuel =>
      simp only [findAux]
      by_cases hroot : d.parent x = x
      · simp only [hroot, ↓reduceIte]
        rw [hroot] at h
        exact (reachable_of_isRoot hroot h).symm
      · simp only [hroot, ↓reduceIte]
        have hlt := hm x hroot
        exact ih hr fuel (by omega)

/-- **Theorem 1 (`find` Correctness):** On any valid DSU, `find d x` returns a root reachable from `x`,
    and it is the unique root reachable from `x`. -/
theorem find_isRoot {d : DSU n} (hd : Valid d) (x : Fin n) :
    IsRoot d (find d x) :=
  findAux_isRoot hd.1 (valid_rankBounded hd) n x (by omega)

theorem find_reachable (d : DSU n) (x : Fin n) :
    Reachable d x (find d x) :=
  findAux_reachable d n x

theorem find_eq_of_reachable_root {d : DSU n} (hd : Valid d) {x r : Fin n}
    (hxr : Reachable d x r) (hr : IsRoot d r) : find d x = r :=
  findAux_eq_of_reachable_root hd.1 (valid_rankBounded hd) hxr hr n (by omega)

theorem find_idempotent {d : DSU n} (hd : Valid d) (x : Fin n) :
    find d (find d x) = find d x :=
  find_eq_of_reachable_root hd (Reachable.refl _) (find_isRoot hd x)

theorem find_eq_of_isRoot {d : DSU n} (hd : Valid d) {r : Fin n} (hr : IsRoot d r) :
    find d r = r :=
  find_eq_of_reachable_root hd (Reachable.refl _) hr

/-! ### Part 3: Decidable Reachability Equivalence -/

theorem reachesBool_sound {d : DSU n} {fuel : Nat} {x target : Fin n}
    (h : reachesBool d fuel x target = true) : Reachable d x target := by
  induction fuel generalizing x with
  | zero =>
    simp only [reachesBool, decide_eq_true_eq] at h
    subst h
    exact Reachable.refl x
  | succ fuel ih =>
    simp only [reachesBool] at h
    by_cases hxt : x = target
    · subst hxt; exact Reachable.refl x
    · simp only [hxt, ↓reduceIte] at h
      by_cases hroot : d.parent x = x
      · simp only [hroot, ↓reduceIte] at h
        cases h
      · simp only [hroot, ↓reduceIte] at h
        exact Reachable.step (ih h)

theorem reachesBool_complete {d : DSU n} (hm : RankMono d) (hb : RankBounded d)
    {x target : Fin n} (h : Reachable d x target)
    (fuel : Nat) (hfuel : n ≤ d.rank x + fuel) :
    reachesBool d fuel x target = true := by
  induction h generalizing fuel with
  | refl x =>
    cases fuel with
    | zero => simp [reachesBool]
    | succ fuel => simp [reachesBool]
  | @step x y h ih =>
    by_cases hxy : x = y
    · subst hxy
      cases fuel with
      | zero => simp [reachesBool]
      | succ fuel => simp [reachesBool]
    · cases fuel with
      | zero => have := hb x; omega
      | succ fuel =>
        simp only [reachesBool, hxy, ↓reduceIte]
        by_cases hroot : d.parent x = x
        · rw [hroot] at h
          exact absurd (reachable_of_isRoot hroot h).symm hxy
        · simp only [hroot, ↓reduceIte]
          have hlt := hm x hroot
          exact ih fuel (by omega)

theorem reachesBool_iff {d : DSU n} (hm : RankMono d) (hb : RankBounded d) (x target : Fin n) :
    reachesBool d n x target = true ↔ Reachable d x target :=
  ⟨reachesBool_sound, fun h => reachesBool_complete hm hb h n (by omega)⟩

/-! ### Part 4: Initial Forest Validity -/

/-- **Theorem 2 (`init` Validity):** The initial forest of `n` singletons satisfies `Valid`. -/
theorem init_valid (n : Nat) : Valid (init n) := by
  constructor
  · intro x hne
    exact absurd rfl hne
  · intro u
    simp only [init, Nat.pow_zero, subtreeSize]
    apply countP_pos_of_mem (a := u) (List.mem_finRange u)
    cases n with
    | zero => exact Fin.elim0 u
    | succ m => simp [reachesBool]

/-! ### Part 5: Single Root-Link Helper for `unionByRank` -/

/-- Links distinct root `a` under root `b`, optionally incrementing `b`'s rank when ranks are equal. -/
private def linkRoots (d : DSU n) (a b : Fin n) (inc : Bool) : DSU n where
  parent := fun z => if z = a then b else d.parent z
  rank := fun z => if inc && z == b then d.rank b + 1 else d.rank z

private theorem linkRoots_reachable_mono {d : DSU n} {a b : Fin n} {inc : Bool}
    (ha : IsRoot d a) {x y : Fin n} (h : Reachable d x y) :
    Reachable (linkRoots d a b inc) x y := by
  induction h with
  | refl z => exact Reachable.refl z
  | @step z w h ih =>
    by_cases hza : z = a
    · subst hza
      have ha' : d.parent z = z := ha
      rw [ha'] at h
      have hwa : w = z := reachable_of_isRoot ha h
      subst hwa
      exact Reachable.refl w
    · have hp : (linkRoots d a b inc).parent z = d.parent z := by
        simp [linkRoots, hza]
      exact Reachable.step (by rw [hp]; exact ih)

private theorem linkRoots_reachable_a_to_b {d : DSU n} {a b : Fin n} {inc : Bool}
    (ha : IsRoot d a) {x : Fin n} (h : Reachable d x a) :
    Reachable (linkRoots d a b inc) x b := by
  have h1 := linkRoots_reachable_mono (b := b) (inc := inc) ha h
  have h2 : Reachable (linkRoots d a b inc) a b := by
    apply Reachable.step
    simp only [linkRoots, ↓reduceIte]
    exact Reachable.refl b
  exact reachable_trans h1 h2

private theorem linkRoots_rankMono {d : DSU n} {a b : Fin n} {inc : Bool}
    (hm : RankMono d) (ha : IsRoot d a) (hb : IsRoot d b) (hab : a ≠ b)
    (hrank : if inc then d.rank a = d.rank b else d.rank a < d.rank b) :
    RankMono (linkRoots d a b inc) := by
  intro z hne
  simp only [linkRoots] at hne ⊢
  by_cases hza : z = a
  · subst hza
    simp only [↓reduceIte] at hne ⊢
    cases inc
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrank ⊢
      exact hrank
    · simp only [Bool.true_and, beq_iff_eq, ↓reduceIte] at hrank ⊢
      simp only [hab, ↓reduceIte]
      omega
  · simp only [hza, ↓reduceIte] at hne ⊢
    have hlt := hm z hne
    have hzb : z ≠ b := by
      intro heq; subst heq; exact hne hb
    cases inc
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hlt
    · simp only [Bool.true_and, beq_iff_eq, hzb, ↓reduceIte]
      by_cases hpb : d.parent z = b
      · rw [hpb] at hlt ⊢
        simp only [↓reduceIte]
        omega
      · simp only [hpb, ↓reduceIte]
        exact hlt

private theorem linkRoots_rankBounded {d : DSU n} {a b : Fin n} {inc : Bool}
    (hd : Valid d) (ha : IsRoot d a) (hb : IsRoot d b) (hab : a ≠ b)
    (hrank : if inc then d.rank a = d.rank b else d.rank a < d.rank b) :
    RankBounded (linkRoots d a b inc) := by
  have hbd := valid_rankBounded hd
  intro z
  simp only [linkRoots]
  cases inc
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hbd z
  · simp only [Bool.true_and, beq_iff_eq]
    by_cases hzb : z = b
    · rw [hzb]
      simp only [↓reduceIte]
      simp only [↓reduceIte] at hrank
      have hdisj : ∀ w : Fin n,
          ¬ (reachesBool d n w a = true ∧ reachesBool d n w b = true) := by
        intro w ⟨hwa, hwb⟩
        have h1 := find_eq_of_reachable_root hd (reachesBool_sound hwa) ha
        have h2 := find_eq_of_reachable_root hd (reachesBool_sound hwb) hb
        exact hab (h1.symm.trans h2)
      have hsum : subtreeSize d a + subtreeSize d b ≤ n := by
        have hle := countP_disjoint_add (r := fun _ => true) (List.finRange n)
          hdisj (fun _ _ => rfl) (fun _ _ => rfl)
        have htr : (List.finRange n).countP (fun _ => true) ≤ n := by
          have := countP_le_length (fun _ => true) (List.finRange n)
          rw [List.length_finRange] at this
          exact this
        unfold subtreeSize
        omega
      have hpa := hd.2 a
      have hpb := hd.2 b
      rw [hrank] at hpa
      have hpow_lt := lt_two_pow (d.rank b + 1)
      have hpow_eq : 2 ^ (d.rank b + 1) = 2 ^ d.rank b + 2 ^ d.rank b := by
        rw [Nat.pow_succ]; omega
      omega
    · simp only [hzb, ↓reduceIte]
      exact hbd z

private theorem linkRoots_valid {d : DSU n} {a b : Fin n} {inc : Bool}
    (hd : Valid d) (ha : IsRoot d a) (hb : IsRoot d b) (hab : a ≠ b)
    (hrank : if inc then d.rank a = d.rank b else d.rank a < d.rank b) :
    Valid (linkRoots d a b inc) := by
  have hm' := linkRoots_rankMono hd.1 ha hb hab hrank
  have hb' := linkRoots_rankBounded hd ha hb hab hrank
  have hbd := valid_rankBounded hd
  refine ⟨hm', ?_⟩
  intro u
  have hmono_sz : subtreeSize d u ≤ subtreeSize (linkRoots d a b inc) u := by
    unfold subtreeSize
    apply countP_mono
    intro w hw
    rw [reachesBool_iff hm' hb']
    rw [reachesBool_iff hd.1 hbd] at hw
    exact linkRoots_reachable_mono ha hw
  change 2 ^ (if inc && u == b then d.rank b + 1 else d.rank u) ≤
    subtreeSize (linkRoots d a b inc) u
  cases inc
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_trans (hd.2 u) hmono_sz
  · simp only [Bool.true_and, beq_iff_eq]
    by_cases hub : u = b
    · rw [hub]
      simp only [↓reduceIte]
      simp only [↓reduceIte] at hrank
      have hdisj : ∀ w : Fin n,
          ¬ (reachesBool d n w a = true ∧ reachesBool d n w b = true) := by
        intro w ⟨hwa, hwb⟩
        have h1 := find_eq_of_reachable_root hd (reachesBool_sound hwa) ha
        have h2 := find_eq_of_reachable_root hd (reachesBool_sound hwb) hb
        exact hab (h1.symm.trans h2)
      have hpa_to_b : ∀ w : Fin n,
          reachesBool d n w a = true → reachesBool (linkRoots d a b true) n w b = true := by
        intro w hw
        rw [reachesBool_iff hm' hb']
        rw [reachesBool_iff hd.1 hbd] at hw
        exact linkRoots_reachable_a_to_b ha hw
      have hpb_to_b : ∀ w : Fin n,
          reachesBool d n w b = true → reachesBool (linkRoots d a b true) n w b = true := by
        intro w hw
        rw [reachesBool_iff hm' hb']
        rw [reachesBool_iff hd.1 hbd] at hw
        exact linkRoots_reachable_mono ha hw
      have hsum : subtreeSize d a + subtreeSize d b ≤ subtreeSize (linkRoots d a b true) b :=
        countP_disjoint_add (List.finRange n) hdisj hpa_to_b hpb_to_b
      have ha_sz := hd.2 a
      have hb_sz := hd.2 b
      rw [hrank] at ha_sz
      have hpow : 2 ^ (d.rank b + 1) = 2 ^ d.rank b + 2 ^ d.rank b := by
        rw [Nat.pow_succ]; omega
      omega
    · simp only [hub, ↓reduceIte]
      exact Nat.le_trans (hd.2 u) hmono_sz

private theorem linkRoots_find {d : DSU n} {a b : Fin n} {inc : Bool}
    (hd : Valid d) (ha : IsRoot d a) (hb : IsRoot d b) (hab : a ≠ b)
    (hrank : if inc then d.rank a = d.rank b else d.rank a < d.rank b)
    (z : Fin n) :
    find (linkRoots d a b inc) z = if find d z = a then b else find d z := by
  have hd' := linkRoots_valid hd ha hb hab hrank
  by_cases hza : find d z = a
  · simp only [hza, ↓reduceIte]
    have hreach_a : Reachable d z a := by rw [← hza]; exact find_reachable d z
    have hreach_b : Reachable (linkRoots d a b inc) z b :=
      linkRoots_reachable_a_to_b ha hreach_a
    have hb' : IsRoot (linkRoots d a b inc) b := by
      simp only [IsRoot, linkRoots, hab.symm, ↓reduceIte]; exact hb
    exact find_eq_of_reachable_root hd' hreach_b hb'
  · simp only [hza, ↓reduceIte]
    have hreach_r : Reachable (linkRoots d a b inc) z (find d z) :=
      linkRoots_reachable_mono ha (find_reachable d z)
    have hr' : IsRoot (linkRoots d a b inc) (find d z) := by
      simp only [IsRoot, linkRoots, hza, ↓reduceIte]
      exact find_isRoot hd z
    exact find_eq_of_reachable_root hd' hreach_r hr'

/-! ### Part 6: Main Theorems for `unionByRank` & Height Bound -/

/-- **Theorem 3 (`unionByRank` Preserves `Valid`):** Merging any two elements preserves
    both rank-monotonicity and the exponential subtree size bound. -/
theorem unionByRank_valid {d : DSU n} (hd : Valid d) (x y : Fin n) :
    Valid (unionByRank d x y) := by
  unfold unionByRank
  dsimp only
  have hrx : IsRoot d (find d x) := find_isRoot hd x
  have hry : IsRoot d (find d y) := find_isRoot hd y
  by_cases heq : find d x = find d y
  · simp only [heq, ↓reduceIte]; exact hd
  · simp only [heq, ↓reduceIte]
    by_cases hlt1 : d.rank (find d x) < d.rank (find d y)
    · simp only [hlt1, ↓reduceIte]
      exact linkRoots_valid (inc := false) hd hrx hry heq (by simp [hlt1])
    · simp only [hlt1, ↓reduceIte]
      by_cases hlt2 : d.rank (find d y) < d.rank (find d x)
      · simp only [hlt2, ↓reduceIte]
        exact linkRoots_valid (inc := false) hd hry hrx (Ne.symm heq) (by simp [hlt2])
      · simp only [hlt2, ↓reduceIte]
        have hr_eq : d.rank (find d y) = d.rank (find d x) := by omega
        have hstep := linkRoots_valid (inc := true) hd hry hrx (Ne.symm heq) (by simp [hr_eq])
        simpa [linkRoots] using hstep

private theorem if_eq_if_iff {α : Type} [DecidableEq α] (a b u v : α) :
    ((if u = a then b else u) = (if v = a then b else v)) ↔
    u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_cases hu : u = a <;> by_cases hv : v = a
  · simp [hu, hv]
  · simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨trivial, h.symm⟩)
    · rintro (h | ⟨_, h⟩ | ⟨_, h2⟩)
      · exact absurd h.symm hv
      · exact h.symm
      · exact False.elim h2
  · simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨h, trivial⟩)
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact False.elim h
      · exact False.elim h
      · exact h
  · simp only [hu, hv, ↓reduceIte]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact False.elim h
      · exact False.elim h

/-- **Theorem 4 (Exact Equivalence Class Merging):** `unionByRank d x y` merges the exact
    equivalence classes of `x` and `y` without affecting any other components. -/
theorem unionByRank_sameSet {d : DSU n} (hd : Valid d) (x y u v : Fin n) :
    SameSet (unionByRank d x y) u v ↔
    SameSet d u v ∨ (SameSet d u x ∧ SameSet d v y) ∨ (SameSet d u y ∧ SameSet d v x) := by
  unfold SameSet unionByRank
  dsimp only
  have hrx : IsRoot d (find d x) := find_isRoot hd x
  have hry : IsRoot d (find d y) := find_isRoot hd y
  by_cases heq : find d x = find d y
  · simp only [heq, ↓reduceIte]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · rw [h1, h2]
      · rw [h1, h2]
  · simp only [heq, ↓reduceIte]
    by_cases hlt1 : d.rank (find d x) < d.rank (find d y)
    · simp only [hlt1, ↓reduceIte]
      have hfu := linkRoots_find (inc := false) hd hrx hry heq (by simp [hlt1]) u
      have hfv := linkRoots_find (inc := false) hd hrx hry heq (by simp [hlt1]) v
      change find (linkRoots d (find d x) (find d y) false) u =
             find (linkRoots d (find d x) (find d y) false) v ↔ _
      rw [hfu, hfv]
      exact if_eq_if_iff (find d x) (find d y) (find d u) (find d v)
    · simp only [hlt1, ↓reduceIte]
      by_cases hlt2 : d.rank (find d y) < d.rank (find d x)
      · simp only [hlt2, ↓reduceIte]
        have hfu := linkRoots_find (inc := false) hd hry hrx (Ne.symm heq) (by simp [hlt2]) u
        have hfv := linkRoots_find (inc := false) hd hry hrx (Ne.symm heq) (by simp [hlt2]) v
        change find (linkRoots d (find d y) (find d x) false) u =
               find (linkRoots d (find d y) (find d x) false) v ↔ _
        rw [hfu, hfv, if_eq_if_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
      · simp only [hlt2, ↓reduceIte]
        have hr_eq : d.rank (find d y) = d.rank (find d x) := by omega
        have hfu := linkRoots_find (inc := true) hd hry hrx (Ne.symm heq) (by simp [hr_eq]) u
        have hfv := linkRoots_find (inc := true) hd hry hrx (Ne.symm heq) (by simp [hr_eq]) v
        have hdef : ({ parent := fun z => if z = find d y then find d x else d.parent z,
                       rank := fun z => if z = find d x then d.rank (find d x) + 1 else d.rank z } : DSU n) =
                    linkRoots d (find d y) (find d x) true := by
          simp [linkRoots]
        rw [hdef, hfu, hfv, if_eq_if_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)

/-- **Theorem 5 (Exponential Subtree Size & $O(\log n)$ Height Bound):**
    In any valid DSU of size `n`, every node `u` satisfies `2 ^ (d.rank u) ≤ subtreeSize d u ≤ n`,
    so `2 ^ (d.rank u) ≤ n` (establishing logarithmic tree height). -/
theorem rank_pow_le_n {d : DSU n} (hd : Valid d) (u : Fin n) :
    2 ^ d.rank u ≤ n :=
  Nat.le_trans (hd.2 u) (subtreeSize_le_n d u)

end Algorithms.UnionFindDisjointSets

#print axioms Algorithms.UnionFindDisjointSets.init_valid
#print axioms Algorithms.UnionFindDisjointSets.find_isRoot
#print axioms Algorithms.UnionFindDisjointSets.find_reachable
#print axioms Algorithms.UnionFindDisjointSets.unionByRank_valid
#print axioms Algorithms.UnionFindDisjointSets.unionByRank_sameSet
#print axioms Algorithms.UnionFindDisjointSets.rank_pow_le_n
