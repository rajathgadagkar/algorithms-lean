namespace Algorithms.LeftistHeap

/-- A leftist min-heap storing `(rank, val, left, right)` at each internal node,
where `rank` is the null-path length (length of the right spine). -/
inductive LHeap where
  | empty : LHeap
  | node (r : Nat) (val : Nat) (left right : LHeap) : LHeap

/-- Null-path length stored at the root (`0` for the empty heap). -/
def rank : LHeap → Nat
  | .empty => 0
  | .node r _ _ _ => r

/-- Number of nodes in the heap. -/
def size : LHeap → Nat
  | .empty => 0
  | .node _ _ l r => 1 + size l + size r

/-- Multiplicity of key `x` in the heap. -/
def count (x : Nat) : LHeap → Nat
  | .empty => 0
  | .node _ v l r => (if v = x then 1 else 0) + count x l + count x r

/-- Every key in `t` is at least `x`. -/
def AllGe (x : Nat) : LHeap → Prop
  | .empty => True
  | .node _ v l r => x ≤ v ∧ AllGe x l ∧ AllGe x r

theorem AllGe.mono {x y : Nat} (hxy : y ≤ x) : ∀ {t : LHeap}, AllGe x t → AllGe y t
  | .empty, _ => trivial
  | .node _ _ _ _, ⟨hv, hl, hr⟩ =>
    ⟨Nat.le_trans hxy hv, AllGe.mono hxy hl, AllGe.mono hxy hr⟩

/-- Min-heap order invariant: every node's key is `≤` all keys in its subtrees. -/
def IsHeap : LHeap → Prop
  | .empty => True
  | .node _ v l r => AllGe v l ∧ AllGe v r ∧ IsHeap l ∧ IsHeap r

/-- Leftist structural invariant: every node stores `rank r + 1` and satisfies
`rank r ≤ rank l` recursively. -/
def IsLeftist : LHeap → Prop
  | .empty => True
  | .node rk _ l r => rk = rank r + 1 ∧ rank r ≤ rank l ∧ IsLeftist l ∧ IsLeftist r

/-- Smart constructor that places the child of larger rank on the left. -/
def makeNode (v : Nat) (l r : LHeap) : LHeap :=
  if rank r ≤ rank l then
    .node (rank r + 1) v l r
  else
    .node (rank l + 1) v r l

theorem makeNode_isLeftist {v : Nat} {l r : LHeap}
    (hl : IsLeftist l) (hr : IsLeftist r) :
    IsLeftist (makeNode v l r) := by
  unfold makeNode
  by_cases h : rank r ≤ rank l
  · simp [h, IsLeftist, hl, hr]
  · simp only [h, ↓reduceIte, IsLeftist]
    exact ⟨trivial, by omega, hr, hl⟩

theorem makeNode_allGe {x v : Nat} {l r : LHeap}
    (hxv : x ≤ v) (hl : AllGe x l) (hr : AllGe x r) :
    AllGe x (makeNode v l r) := by
  unfold makeNode
  by_cases h : rank r ≤ rank l
  · simp only [h, ↓reduceIte, AllGe]
    exact ⟨hxv, hl, hr⟩
  · simp only [h, ↓reduceIte, AllGe]
    exact ⟨hxv, hr, hl⟩

theorem makeNode_isHeap {v : Nat} {l r : LHeap}
    (hgl : AllGe v l) (hgr : AllGe v r) (hl : IsHeap l) (hr : IsHeap r) :
    IsHeap (makeNode v l r) := by
  unfold makeNode
  by_cases h : rank r ≤ rank l
  · simp only [h, ↓reduceIte, IsHeap]
    exact ⟨hgl, hgr, hl, hr⟩
  · simp only [h, ↓reduceIte, IsHeap]
    exact ⟨hgr, hgl, hr, hl⟩

theorem makeNode_count (x v : Nat) (l r : LHeap) :
    count x (makeNode v l r) = (if v = x then 1 else 0) + count x l + count x r := by
  unfold makeNode
  by_cases h : rank r ≤ rank l
  · simp [h, count]
  · simp only [h, ↓reduceIte, count]
    omega

/-- Merges two leftist heaps along their right spines. -/
def merge : LHeap → LHeap → LHeap
  | .empty, t₂ => t₂
  | .node r₁ v₁ l₁ ri₁, .empty => .node r₁ v₁ l₁ ri₁
  | .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂ =>
    if v₁ ≤ v₂ then
      makeNode v₁ l₁ (merge ri₁ (.node r₂ v₂ l₂ ri₂))
    else
      makeNode v₂ l₂ (merge (.node r₁ v₁ l₁ ri₁) ri₂)
termination_by t₁ t₂ => size t₁ + size t₂
decreasing_by
  all_goals simp [size]; omega

/-- Counts the number of recursive calls (right-spine steps) performed by `merge`. -/
def mergeSteps : LHeap → LHeap → Nat
  | .empty, _ => 1
  | .node _ _ _ _, .empty => 1
  | .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂ =>
    if v₁ ≤ v₂ then
      1 + mergeSteps ri₁ (.node r₂ v₂ l₂ ri₂)
    else
      1 + mergeSteps (.node r₁ v₁ l₁ ri₁) ri₂
termination_by t₁ t₂ => size t₁ + size t₂
decreasing_by
  all_goals simp [size]; omega

/-- Inserts key `x` into heap `t` by merging a singleton node. -/
def insert (x : Nat) (t : LHeap) : LHeap :=
  merge (.node 1 x .empty .empty) t

/-- Returns the minimum key (root key) if the heap is non-empty. -/
def findMin : LHeap → Option Nat
  | .empty => none
  | .node _ v _ _ => some v

/-- Deletes the minimum key by merging the left and right children of the root. -/
def deleteMin : LHeap → LHeap
  | .empty => .empty
  | .node _ _ l r => merge l r

/-- **Theorem 1 (Leftist Rank Property / Crane–Knuth Bound):**
In any leftist heap `t`, `2 ^ rank t ≤ size t + 1`, so `rank t ≤ log₂ (size t + 1)`. -/
theorem leftist_rank_bound : ∀ t : LHeap, IsLeftist t → 2 ^ rank t ≤ size t + 1
  | .empty, _ => by simp [rank, size]
  | .node rk v l r, ⟨hrk, hle, hl, hr⟩ => by
    have ihl := leftist_rank_bound l hl
    have ihr := leftist_rank_bound r hr
    have hpow : 2 ^ rank r ≤ 2 ^ rank l := Nat.pow_le_pow_right (by omega) hle
    simp only [rank, size]
    rw [hrk, Nat.pow_succ]
    omega

theorem merge_isLeftist_aux :
    ∀ (n : Nat) (t₁ t₂ : LHeap), size t₁ + size t₂ ≤ n →
      IsLeftist t₁ → IsLeftist t₂ → IsLeftist (merge t₁ t₂)
  | _, .empty, t₂, _, _, h₂ => by
    rw [merge]; exact h₂
  | _, .node r₁ v₁ l₁ ri₁, .empty, _, h₁, _ => by
    rw [merge]; exact h₁
  | 0, .node _ _ _ _, .node _ _ _ _, hsz, _, _ => by
    simp [size] at hsz
  | n + 1, .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂, hsz, h₁, h₂ => by
    rw [merge]
    rcases h₁ with ⟨hr₁, hle₁, hl₁, hri₁⟩
    rcases h₂ with ⟨hr₂, hle₂, hl₂, hri₂⟩
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte]
      have hsub : size ri₁ + size (.node r₂ v₂ l₂ ri₂) ≤ n := by
        simp [size] at hsz ⊢; omega
      exact makeNode_isLeftist hl₁ (merge_isLeftist_aux n ri₁ (.node r₂ v₂ l₂ ri₂) hsub hri₁ ⟨hr₂, hle₂, hl₂, hri₂⟩)
    · simp only [hv, ↓reduceIte]
      have hsub : size (.node r₁ v₁ l₁ ri₁) + size ri₂ ≤ n := by
        simp [size] at hsz ⊢; omega
      exact makeNode_isLeftist hl₂ (merge_isLeftist_aux n (.node r₁ v₁ l₁ ri₁) ri₂ hsub ⟨hr₁, hle₁, hl₁, hri₁⟩ hri₂)

/-- **Theorem 2a:** `merge` preserves `IsLeftist`. -/
theorem merge_isLeftist {t₁ t₂ : LHeap} (h₁ : IsLeftist t₁) (h₂ : IsLeftist t₂) :
    IsLeftist (merge t₁ t₂) :=
  merge_isLeftist_aux (size t₁ + size t₂) t₁ t₂ (Nat.le_refl _) h₁ h₂

theorem merge_allGe_aux :
    ∀ (n : Nat) (x : Nat) (t₁ t₂ : LHeap), size t₁ + size t₂ ≤ n →
      AllGe x t₁ → AllGe x t₂ → AllGe x (merge t₁ t₂)
  | _, _, .empty, t₂, _, _, h₂ => by
    rw [merge]; exact h₂
  | _, _, .node r₁ v₁ l₁ ri₁, .empty, _, h₁, _ => by
    rw [merge]; exact h₁
  | 0, _, .node _ _ _ _, .node _ _ _ _, hsz, _, _ => by
    simp [size] at hsz
  | n + 1, x, .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂, hsz, h₁, h₂ => by
    rw [merge]
    rcases h₁ with ⟨hv₁, hl₁, hri₁⟩
    rcases h₂ with ⟨hv₂, hl₂, hri₂⟩
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte]
      have hsub : size ri₁ + size (.node r₂ v₂ l₂ ri₂) ≤ n := by
        simp [size] at hsz ⊢; omega
      exact makeNode_allGe hv₁ hl₁ (merge_allGe_aux n x ri₁ (.node r₂ v₂ l₂ ri₂) hsub hri₁ ⟨hv₂, hl₂, hri₂⟩)
    · simp only [hv, ↓reduceIte]
      have hsub : size (.node r₁ v₁ l₁ ri₁) + size ri₂ ≤ n := by
        simp [size] at hsz ⊢; omega
      exact makeNode_allGe hv₂ hl₂ (merge_allGe_aux n x (.node r₁ v₁ l₁ ri₁) ri₂ hsub ⟨hv₁, hl₁, hri₁⟩ hri₂)

theorem merge_allGe {x : Nat} {t₁ t₂ : LHeap} (h₁ : AllGe x t₁) (h₂ : AllGe x t₂) :
    AllGe x (merge t₁ t₂) :=
  merge_allGe_aux (size t₁ + size t₂) x t₁ t₂ (Nat.le_refl _) h₁ h₂

theorem merge_isHeap_aux :
    ∀ (n : Nat) (t₁ t₂ : LHeap), size t₁ + size t₂ ≤ n →
      IsHeap t₁ → IsHeap t₂ → IsHeap (merge t₁ t₂)
  | _, .empty, t₂, _, _, h₂ => by
    rw [merge]; exact h₂
  | _, .node r₁ v₁ l₁ ri₁, .empty, _, h₁, _ => by
    rw [merge]; exact h₁
  | 0, .node _ _ _ _, .node _ _ _ _, hsz, _, _ => by
    simp [size] at hsz
  | n + 1, .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂, hsz, h₁, h₂ => by
    rw [merge]
    rcases h₁ with ⟨hgl₁, hgr₁, hl₁, hri₁⟩
    rcases h₂ with ⟨hgl₂, hgr₂, hl₂, hri₂⟩
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte]
      have hsub : size ri₁ + size (.node r₂ v₂ l₂ ri₂) ≤ n := by
        simp [size] at hsz ⊢; omega
      have hge2 : AllGe v₁ (.node r₂ v₂ l₂ ri₂) :=
        ⟨hv, AllGe.mono hv hgl₂, AllGe.mono hv hgr₂⟩
      exact makeNode_isHeap hgl₁ (merge_allGe hgr₁ hge2) hl₁
        (merge_isHeap_aux n ri₁ (.node r₂ v₂ l₂ ri₂) hsub hri₁ ⟨hgl₂, hgr₂, hl₂, hri₂⟩)
    · simp only [hv, ↓reduceIte]
      have hv' : v₂ ≤ v₁ := by omega
      have hsub : size (.node r₁ v₁ l₁ ri₁) + size ri₂ ≤ n := by
        simp [size] at hsz ⊢; omega
      have hge1 : AllGe v₂ (.node r₁ v₁ l₁ ri₁) :=
        ⟨hv', AllGe.mono hv' hgl₁, AllGe.mono hv' hgr₁⟩
      exact makeNode_isHeap hgl₂ (merge_allGe hge1 hgr₂) hl₂
        (merge_isHeap_aux n (.node r₁ v₁ l₁ ri₁) ri₂ hsub ⟨hgl₁, hgr₁, hl₁, hri₁⟩ hri₂)

/-- **Theorem 2b:** `merge` preserves `IsHeap`. -/
theorem merge_isHeap {t₁ t₂ : LHeap} (h₁ : IsHeap t₁) (h₂ : IsHeap t₂) :
    IsHeap (merge t₁ t₂) :=
  merge_isHeap_aux (size t₁ + size t₂) t₁ t₂ (Nat.le_refl _) h₁ h₂

theorem merge_count_aux :
    ∀ (n : Nat) (x : Nat) (t₁ t₂ : LHeap), size t₁ + size t₂ ≤ n →
      count x (merge t₁ t₂) = count x t₁ + count x t₂
  | _, x, .empty, t₂, _ => by
    rw [merge]; simp [count]
  | _, x, .node r₁ v₁ l₁ ri₁, .empty, _ => by
    rw [merge]; simp [count]
  | 0, _, .node _ _ _ _, .node _ _ _ _, hsz => by
    simp [size] at hsz
  | n + 1, x, .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂, hsz => by
    rw [merge]
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte, makeNode_count]
      have hsub : size ri₁ + size (.node r₂ v₂ l₂ ri₂) ≤ n := by
        simp [size] at hsz ⊢; omega
      have ih := merge_count_aux n x ri₁ (.node r₂ v₂ l₂ ri₂) hsub
      rw [ih]
      simp only [count]
      omega
    · simp only [hv, ↓reduceIte, makeNode_count]
      have hsub : size (.node r₁ v₁ l₁ ri₁) + size ri₂ ≤ n := by
        simp [size] at hsz ⊢; omega
      have ih := merge_count_aux n x (.node r₁ v₁ l₁ ri₁) ri₂ hsub
      rw [ih]
      simp only [count]
      omega

/-- **Theorem 2c:** `merge` preserves element multiplicities (`count`). -/
theorem merge_count (x : Nat) (t₁ t₂ : LHeap) :
    count x (merge t₁ t₂) = count x t₁ + count x t₂ :=
  merge_count_aux (size t₁ + size t₂) x t₁ t₂ (Nat.le_refl _)

/-- `insert` preserves `IsLeftist`, `IsHeap`, and increments `count` at the inserted key. -/
theorem insert_isLeftist {x : Nat} {t : LHeap} (h : IsLeftist t) :
    IsLeftist (insert x t) :=
  merge_isLeftist ⟨rfl, Nat.le_refl 0, trivial, trivial⟩ h

theorem insert_isHeap {x : Nat} {t : LHeap} (h : IsHeap t) :
    IsHeap (insert x t) :=
  merge_isHeap ⟨trivial, trivial, trivial, trivial⟩ h

theorem insert_count (x y : Nat) (t : LHeap) :
    count y (insert x t) = (if x = y then 1 else 0) + count y t := by
  simp [insert, merge_count, count]

/-- `deleteMin` preserves `IsLeftist`, `IsHeap`, and removes one occurrence of the root key. -/
theorem deleteMin_isLeftist {t : LHeap} (h : IsLeftist t) :
    IsLeftist (deleteMin t) := by
  cases t with
  | empty => trivial
  | node _ _ l r => exact merge_isLeftist h.2.2.1 h.2.2.2

theorem deleteMin_isHeap {t : LHeap} (h : IsHeap t) :
    IsHeap (deleteMin t) := by
  cases t with
  | empty => trivial
  | node _ _ l r => exact merge_isHeap h.2.2.1 h.2.2.2

theorem deleteMin_count (x r v : Nat) (l ri : LHeap) :
    count x (deleteMin (.node r v l ri)) + (if v = x then 1 else 0) =
      count x (.node r v l ri) := by
  simp only [deleteMin, merge_count, count]
  omega

theorem mergeSteps_le_rank_add_aux :
    ∀ (n : Nat) (t₁ t₂ : LHeap), size t₁ + size t₂ ≤ n →
      IsLeftist t₁ → IsLeftist t₂ →
      mergeSteps t₁ t₂ ≤ rank t₁ + rank t₂ + 1
  | _, .empty, t₂, _, _, _ => by
    rw [mergeSteps]; simp [rank]
  | _, .node r₁ v₁ l₁ ri₁, .empty, _, _, _ => by
    rw [mergeSteps]; simp [rank]
  | 0, .node _ _ _ _, .node _ _ _ _, hsz, _, _ => by
    simp [size] at hsz
  | n + 1, .node r₁ v₁ l₁ ri₁, .node r₂ v₂ l₂ ri₂, hsz, h₁, h₂ => by
    rw [mergeSteps]
    rcases h₁ with ⟨hr₁, hle₁, hl₁, hri₁⟩
    rcases h₂ with ⟨hr₂, hle₂, hl₂, hri₂⟩
    by_cases hv : v₁ ≤ v₂
    · simp only [hv, ↓reduceIte]
      have hsub : size ri₁ + size (.node r₂ v₂ l₂ ri₂) ≤ n := by
        simp [size] at hsz ⊢; omega
      have ih := mergeSteps_le_rank_add_aux n ri₁ (.node r₂ v₂ l₂ ri₂) hsub hri₁ ⟨hr₂, hle₂, hl₂, hri₂⟩
      change mergeSteps ri₁ (.node r₂ v₂ l₂ ri₂) ≤ rank ri₁ + r₂ + 1 at ih
      change 1 + mergeSteps ri₁ (.node r₂ v₂ l₂ ri₂) ≤ r₁ + r₂ + 1
      omega
    · simp only [hv, ↓reduceIte]
      have hsub : size (.node r₁ v₁ l₁ ri₁) + size ri₂ ≤ n := by
        simp [size] at hsz ⊢; omega
      have ih := mergeSteps_le_rank_add_aux n (.node r₁ v₁ l₁ ri₁) ri₂ hsub ⟨hr₁, hle₁, hl₁, hri₁⟩ hri₂
      change mergeSteps (.node r₁ v₁ l₁ ri₁) ri₂ ≤ r₁ + rank ri₂ + 1 at ih
      change 1 + mergeSteps (.node r₁ v₁ l₁ ri₁) ri₂ ≤ r₁ + r₂ + 1
      omega

/-- **Theorem 3 (Right-Spine Merge Step Bound):**
Merging two leftist heaps `t₁` and `t₂` performs at most `rank t₁ + rank t₂ + 1` steps. -/
theorem mergeSteps_le_rank_add {t₁ t₂ : LHeap}
    (h₁ : IsLeftist t₁) (h₂ : IsLeftist t₂) :
    mergeSteps t₁ t₂ ≤ rank t₁ + rank t₂ + 1 :=
  mergeSteps_le_rank_add_aux (size t₁ + size t₂) t₁ t₂ (Nat.le_refl _) h₁ h₂

/-- **Corollary (Logarithmic Merge Bound in Exponential Form):**
`2 ^ (mergeSteps t₁ t₂ - 1) ≤ (size t₁ + 1) * (size t₂ + 1)`, establishing
`mergeSteps t₁ t₂ ≤ ⌊log₂(size t₁ + 1)⌋ + ⌊log₂(size t₂ + 1)⌋ + 1 = O(log n₁ + log n₂)`. -/
theorem mergeSteps_exp_bound {t₁ t₂ : LHeap}
    (h₁ : IsLeftist t₁) (h₂ : IsLeftist t₂) :
    2 ^ (mergeSteps t₁ t₂ - 1) ≤ (size t₁ + 1) * (size t₂ + 1) := by
  have hs := mergeSteps_le_rank_add h₁ h₂
  have hb₁ := leftist_rank_bound t₁ h₁
  have hb₂ := leftist_rank_bound t₂ h₂
  have hpow : 2 ^ (mergeSteps t₁ t₂ - 1) ≤ 2 ^ (rank t₁ + rank t₂) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_add] at hpow
  exact Nat.le_trans hpow (Nat.mul_le_mul hb₁ hb₂)

end Algorithms.LeftistHeap

#print axioms Algorithms.LeftistHeap.leftist_rank_bound
#print axioms Algorithms.LeftistHeap.merge_isLeftist
#print axioms Algorithms.LeftistHeap.merge_isHeap
#print axioms Algorithms.LeftistHeap.merge_count
#print axioms Algorithms.LeftistHeap.mergeSteps_le_rank_add
#print axioms Algorithms.LeftistHeap.mergeSteps_exp_bound
