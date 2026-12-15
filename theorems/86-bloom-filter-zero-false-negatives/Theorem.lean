namespace Algorithms.BloomFilter

/-- A `k`-hash Bloom filter over `m` bits, represented as a bit array `Fin m → Bool`. -/
abbrev BloomFilter (m : Nat) := Fin m → Bool

/-- Returns `true` iff `p i = true` for some `i : Fin n`. -/
def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p =>
    anyFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || p ⟨n, Nat.lt_succ_self n⟩

/-- Returns `true` iff `p i = true` for all `i : Fin n`. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p =>
    allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

/-- Counts the number of indices `i : Fin n` with `p i = true`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

theorem anyFin_eq_true_iff :
    ∀ {n : Nat} {p : Fin n → Bool}, anyFin n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => by
    constructor
    · intro h; simp [anyFin] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, p => by
    simp only [anyFin, Bool.or_eq_true, anyFin_eq_true_iff]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < n
      · left
        exact ⟨⟨i.val, hlt⟩, hi⟩
      · right
        have heq : i.val = n := by omega
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
        rw [← hfin]
        exact hi

theorem allFin_eq_true_iff :
    ∀ {n : Nat} {p : Fin n → Bool}, allFin n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, p => by
    simp only [allFin, Bool.and_eq_true, allFin_eq_true_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      by_cases hlt : i.val < n
      · exact hinit ⟨i.val, hlt⟩
      · have heq : i.val = n := by omega
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
        rw [hfin]
        exact hlast
    · intro hall
      exact ⟨fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hall ⟨n, Nat.lt_succ_self n⟩⟩

theorem countFin_le : ∀ (n : Nat) (p : Fin n → Bool), countFin n p ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, p => by
    simp only [countFin]
    have ih := countFin_le n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases p ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem countFin_zero : ∀ (n : Nat), countFin n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [countFin]
    rw [countFin_zero n]
    rfl

theorem countFin_setBit_le :
    ∀ (m : Nat) (bf : BloomFilter m) (idx : Nat),
      countFin m (fun b => bf b || decide (b.val = idx)) ≤ countFin m bf + 1
  | 0, _, _ => by simp [countFin]
  | m + 1, bf, idx => by
    simp only [countFin]
    by_cases h : m = idx
    · have heq :
        countFin m (fun i : Fin m => bf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ || decide (i.val = idx)) =
        countFin m (fun i : Fin m => bf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have hfun :
            (fun i : Fin m => bf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ || decide (i.val = idx)) =
            (fun i : Fin m => bf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          funext i
          have hne : i.val ≠ idx := by omega
          simp [hne]
        rw [hfun]
      rw [heq]
      have hdec : decide (m = idx) = true := decide_eq_true h
      simp only [hdec, Bool.or_true, ↓reduceIte]
      split <;> omega
    · have ih := countFin_setBit_le m (fun i => bf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) idx
      have hdec : decide (m = idx) = false := decide_eq_false h
      simp only [hdec, Bool.or_false]
      omega

/-- The empty Bloom filter with all bits cleared. -/
def empty (m : Nat) : BloomFilter m := fun _ => false

/-- Sets a single bit `idx` in a Bloom filter. -/
def setBit {m : Nat} (bf : BloomFilter m) (idx : Fin m) : BloomFilter m :=
  fun b => bf b || decide (b.val = idx.val)

/-- Inserts the first `r` hash positions of `f` into `bf`. -/
def insertHashes {m : Nat} : (r : Nat) → (Fin r → Fin m) → BloomFilter m → BloomFilter m
  | 0, _, bf => bf
  | r + 1, f, bf =>
    setBit (insertHashes r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf)
      (f ⟨r, Nat.lt_succ_self r⟩)

/-- Inserts a single element `x` into `bf` using hash family `h`. -/
def insert {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x : α) : BloomFilter m :=
  insertHashes k (fun j => h j x) bf

/-- Inserts all elements of `xs` into an initially empty Bloom filter. -/
def insertAll {α : Type} {k m : Nat} (h : Fin k → α → Fin m) (xs : List α) : BloomFilter m :=
  xs.foldl (insert h) (empty m)

/-- Queries whether all `k` hashed bit positions of `x` are set in `bf`. -/
def query {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x : α) : Bool :=
  allFin k (fun j => bf (h j x))

/-- Bitwise OR (union) of two Bloom filters of the same size. -/
def union {m : Nat} (bf₁ bf₂ : BloomFilter m) : BloomFilter m :=
  fun b => bf₁ b || bf₂ b

/-- Number of bits set to `true` in a Bloom filter. -/
def bitCount {m : Nat} (bf : BloomFilter m) : Nat :=
  countFin m bf

theorem insertHashes_apply {m : Nat} :
    ∀ (r : Nat) (f : Fin r → Fin m) (bf : BloomFilter m) (b : Fin m),
      insertHashes r f bf b = true ↔ bf b = true ∨ ∃ j : Fin r, f j = b
  | 0, _, bf, b => by
    simp only [insertHashes]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, _⟩)
      · exact h
      · exact Fin.elim0 j
  | r + 1, f, bf, b => by
    simp only [insertHashes, setBit, Bool.or_eq_true, decide_eq_true_eq]
    rw [insertHashes_apply r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf b]
    constructor
    · rintro ((hbf | ⟨j, hj⟩) | hlast)
      · exact Or.inl hbf
      · exact Or.inr ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
      · exact Or.inr ⟨⟨r, Nat.lt_succ_self r⟩, Fin.ext hlast.symm⟩
    · rintro (hbf | ⟨j, hj⟩)
      · exact Or.inl (Or.inl hbf)
      · by_cases hlt : j.val < r
        · exact Or.inl (Or.inr ⟨⟨j.val, hlt⟩, hj⟩)
        · have heq : j.val = r := by omega
          have hfin : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext heq
          rw [hfin] at hj
          exact Or.inr (congrArg Fin.val hj).symm

theorem insert_apply {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x : α) (b : Fin m) :
    insert h bf x b = true ↔ bf b = true ∨ ∃ j : Fin k, h j x = b :=
  insertHashes_apply k (fun j => h j x) bf b

theorem foldl_insert_apply {α : Type} {k m : Nat} (h : Fin k → α → Fin m) :
    ∀ (xs : List α) (bf : BloomFilter m) (b : Fin m),
      xs.foldl (insert h) bf b = true ↔ bf b = true ∨ ∃ x ∈ xs, ∃ j : Fin k, h j x = b
  | [], bf, b => by
    simp only [List.foldl_nil]
    constructor
    · intro hbf; exact Or.inl hbf
    · rintro (hbf | ⟨_, hmem, _⟩)
      · exact hbf
      · cases hmem
  | x :: xs, bf, b => by
    simp only [List.foldl_cons]
    rw [foldl_insert_apply h xs (insert h bf x) b, insert_apply h bf x b]
    constructor
    · rintro ((hbf | ⟨j, hj⟩) | ⟨y, hy, j, hj⟩)
      · exact Or.inl hbf
      · exact Or.inr ⟨x, List.Mem.head _, j, hj⟩
      · exact Or.inr ⟨y, List.Mem.tail _ hy, j, hj⟩
    · rintro (hbf | ⟨y, hy, j, hj⟩)
      · exact Or.inl (Or.inl hbf)
      · cases hy with
        | head => exact Or.inl (Or.inr ⟨j, hj⟩)
        | tail _ hmem => exact Or.inr ⟨y, hmem, j, hj⟩

theorem insertAll_apply {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (xs : List α) (b : Fin m) :
    insertAll h xs b = true ↔ ∃ x ∈ xs, ∃ j : Fin k, h j x = b := by
  unfold insertAll
  rw [foldl_insert_apply h xs (empty m) b]
  simp [empty]

theorem query_eq_true_iff {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x : α) :
    query h bf x = true ↔ ∀ j : Fin k, bf (h j x) = true :=
  allFin_eq_true_iff

/-- **Theorem 1 (Zero False Negatives):** Every inserted element is reported present. -/
theorem zero_false_negatives {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (xs : List α) (x : α) (hx : x ∈ xs) :
    query h (insertAll h xs) x = true := by
  rw [query_eq_true_iff]
  intro j
  rw [insertAll_apply]
  exact ⟨x, hx, j, rfl⟩

/-- **Theorem 2a (Bitwise Monotonicity):** Setting additional bits preserves positive queries. -/
theorem query_mono {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    {bf₁ bf₂ : BloomFilter m} (hsub : ∀ b, bf₁ b = true → bf₂ b = true)
    (x : α) (hq : query h bf₁ x = true) :
    query h bf₂ x = true := by
  rw [query_eq_true_iff] at hq ⊢
  intro j
  exact hsub (h j x) (hq j)

/-- **Theorem 2b (Insertion Monotonicity):** Inserting an element never turns a `true` query to `false`. -/
theorem insert_mono {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x y : α) (hq : query h bf x = true) :
    query h (insert h bf y) x = true := by
  apply query_mono h _ x hq
  intro b hb
  rw [insert_apply]
  exact Or.inl hb

/-- **Theorem 2c (Batch Insertion Monotonicity):** Inserting any list of elements never turns a `true` query to `false`. -/
theorem foldl_insert_mono {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (ys : List α) (x : α) (hq : query h bf x = true) :
    query h (ys.foldl (insert h) bf) x = true := by
  apply query_mono h _ x hq
  intro b hb
  rw [foldl_insert_apply]
  exact Or.inl hb

/-- **Theorem 3a (Union Homomorphism):** Building a filter on `xs ++ ys` equals the bitwise OR of the filters on `xs` and `ys`. -/
theorem insertAll_append_eq_union {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (xs ys : List α) :
    insertAll h (xs ++ ys) = union (insertAll h xs) (insertAll h ys) := by
  funext b
  cases hl : insertAll h (xs ++ ys) b <;> cases hr : union (insertAll h xs) (insertAll h ys) b
  · rfl
  · exfalso
    have hrt : union (insertAll h xs) (insertAll h ys) b = true := hr
    simp only [union, Bool.or_eq_true, insertAll_apply] at hrt
    have hlt : insertAll h (xs ++ ys) b = true := by
      rw [insertAll_apply]
      rcases hrt with ⟨x, hx, j, hj⟩ | ⟨x, hx, j, hj⟩
      · exact ⟨x, List.mem_append_left ys hx, j, hj⟩
      · exact ⟨x, List.mem_append_right xs hx, j, hj⟩
    rw [hl] at hlt
    cases hlt
  · exfalso
    have hlt : insertAll h (xs ++ ys) b = true := hl
    rw [insertAll_apply] at hlt
    rcases hlt with ⟨x, hx, j, hj⟩
    have hrt : union (insertAll h xs) (insertAll h ys) b = true := by
      simp only [union, Bool.or_eq_true, insertAll_apply]
      rcases List.mem_append.mp hx with hxs | hys
      · exact Or.inl ⟨x, hxs, j, hj⟩
      · exact Or.inr ⟨x, hys, j, hj⟩
    rw [hr] at hrt
    cases hrt
  · rfl

/-- **Theorem 3b (Union Query Soundness):** A positive query in either filter remains positive in their union. -/
theorem query_union_of_or {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf₁ bf₂ : BloomFilter m) (x : α)
    (hor : query h bf₁ x = true ∨ query h bf₂ x = true) :
    query h (union bf₁ bf₂) x = true := by
  rcases hor with h1 | h2
  · apply query_mono h _ x h1
    intro b hb
    simp [union, hb]
  · apply query_mono h _ x h2
    intro b hb
    simp [union, hb]

theorem bitCount_insertHashes_le {m : Nat} :
    ∀ (r : Nat) (f : Fin r → Fin m) (bf : BloomFilter m),
      bitCount (insertHashes r f bf) ≤ bitCount bf + r
  | 0, _, bf => by simp [insertHashes, bitCount]
  | r + 1, f, bf => by
    simp only [insertHashes, bitCount]
    have hstep := countFin_setBit_le m
      (insertHashes r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf)
      (f ⟨r, Nat.lt_succ_self r⟩).val
    have ih := bitCount_insertHashes_le r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf
    simp only [bitCount] at ih
    have hdef : setBit (insertHashes r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf)
        (f ⟨r, Nat.lt_succ_self r⟩) =
        (fun b => insertHashes r (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) bf b ||
          decide (b.val = (f ⟨r, Nat.lt_succ_self r⟩).val)) := rfl
    rw [hdef]
    omega

theorem bitCount_insert_le {α : Type} {k m : Nat} (h : Fin k → α → Fin m)
    (bf : BloomFilter m) (x : α) :
    bitCount (insert h bf x) ≤ bitCount bf + k :=
  bitCount_insertHashes_le k (fun j => h j x) bf

theorem bitCount_foldl_insert_le {α : Type} {k m : Nat} (h : Fin k → α → Fin m) :
    ∀ (xs : List α) (bf : BloomFilter m),
      bitCount (xs.foldl (insert h) bf) ≤ bitCount bf + k * xs.length
  | [], bf => by simp
  | x :: xs, bf => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := bitCount_foldl_insert_le h xs (insert h bf x)
    have h1 := bitCount_insert_le h bf x
    have hmul : k * (xs.length + 1) = k + k * xs.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    omega

/-- **Theorem 4 (Bit Saturation Bound):** After inserting `xs`, at most `min m (k * xs.length)` bits are set. -/
theorem bitCount_insertAll_le {α : Type} {k m : Nat} (h : Fin k → α → Fin m) (xs : List α) :
    bitCount (insertAll h xs) ≤ min m (k * xs.length) := by
  have hm : bitCount (insertAll h xs) ≤ m := countFin_le m (insertAll h xs)
  have hk : bitCount (insertAll h xs) ≤ k * xs.length := by
    unfold insertAll
    have hfold := bitCount_foldl_insert_le h xs (empty m)
    have hemp : bitCount (empty m) = 0 := countFin_zero m
    omega
  omega

end Algorithms.BloomFilter

#print axioms Algorithms.BloomFilter.zero_false_negatives
#print axioms Algorithms.BloomFilter.query_mono
#print axioms Algorithms.BloomFilter.insert_mono
#print axioms Algorithms.BloomFilter.foldl_insert_mono
#print axioms Algorithms.BloomFilter.insertAll_append_eq_union
#print axioms Algorithms.BloomFilter.query_union_of_or
#print axioms Algorithms.BloomFilter.bitCount_insertAll_le
