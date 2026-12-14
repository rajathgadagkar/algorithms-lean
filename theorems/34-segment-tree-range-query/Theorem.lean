/-
  Theorem 34: Segment Tree — Range-Sum Query & Point-Update Correctness
  (Bentley 1977)

  Pure Lean 4 formalization with zero external dependencies.
-/

namespace Algorithms.SegmentTreeRangeQuery

/-- Sum of `a i` for `i ∈ [lo, lo + len - 1]`. -/
def rangeSumLen (a : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => a lo + rangeSumLen a (lo + 1) len

/-- Inclusive range sum `∑_{i = lo}^{hi} a i`, equal to `0` when `hi < lo`. -/
def rangeSum (a : Nat → Nat) (lo hi : Nat) : Nat :=
  if lo ≤ hi then rangeSumLen a lo (hi - lo + 1) else 0

/-- Point-updated array function: `a[idx := val]`. -/
def updateFn (a : Nat → Nat) (idx val : Nat) : Nat → Nat :=
  fun i => if i = idx then val else a i

/-- Binary Segment Tree storing cached range sums. -/
inductive SegTree where
  | leaf : Nat → Nat → SegTree
  | node : Nat → Nat → Nat → SegTree → SegTree → SegTree

/-- Cached sum stored at the root of a segment tree. -/
def nodeSum : SegTree → Nat
  | .leaf _ v => v
  | .node _ _ s _ _ => s

/-- Height of a segment tree (1 for a leaf, `max (height l) (height r) + 1` for an internal node). -/
def height : SegTree → Nat
  | .leaf _ _ => 1
  | .node _ _ _ l r => max (height l) (height r) + 1

/-- Builds a segment tree over the inclusive range `[lo, hi]` from array `a`. -/
def build (a : Nat → Nat) (lo hi : Nat) : SegTree :=
  if lo < hi then
    let mid := (lo + hi) / 2
    let left := build a lo mid
    let right := build a (mid + 1) hi
    .node lo hi (nodeSum left + nodeSum right) left right
  else
    .leaf lo (a lo)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Segment tree structural and node-sum invariant over `[lo, hi]` with respect to array `a`. -/
def Valid (a : Nat → Nat) : Nat → Nat → SegTree → Prop
  | lo, hi, .leaf idx val =>
      lo = hi ∧ idx = lo ∧ val = a lo
  | lo, hi, .node l r s left right =>
      lo < hi ∧ l = lo ∧ r = hi ∧
      s = rangeSum a lo hi ∧
      Valid a lo ((lo + hi) / 2) left ∧
      Valid a ((lo + hi) / 2 + 1) hi right

/-- Range-sum query over the inclusive interval `[ql, qr]`. -/
def query (ql qr : Nat) : SegTree → Nat
  | .leaf idx val =>
      if ql ≤ idx ∧ idx ≤ qr then val else 0
  | .node lo hi sum left right =>
      if qr < lo ∨ hi < ql then 0
      else if ql ≤ lo ∧ hi ≤ qr then sum
      else query ql qr left + query ql qr right

/-- Point update setting index `idx` to `val` and recomputing ancestor sums. -/
def update (idx val : Nat) : SegTree → SegTree
  | .leaf i v =>
      if idx = i then .leaf i val else .leaf i v
  | .node lo hi s left right =>
      if idx < lo ∨ hi < idx then
        .node lo hi s left right
      else
        let mid := (lo + hi) / 2
        if idx ≤ mid then
          let left' := update idx val left
          .node lo hi (nodeSum left' + nodeSum right) left' right
        else
          let right' := update idx val right
          .node lo hi (nodeSum left + nodeSum right') left right'

/-! ### Part 1: Range-Sum Lemmas -/

theorem rangeSumLen_add (a : Nat → Nat) (lo m n : Nat) :
    rangeSumLen a lo (m + n) = rangeSumLen a lo m + rangeSumLen a (lo + m) n := by
  induction m generalizing lo with
  | zero => simp [rangeSumLen]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1]
    simp only [rangeSumLen, ih (lo + 1)]
    have h2 : lo + 1 + m = lo + (m + 1) := by omega
    rw [h2]
    omega

theorem rangeSum_singleton (a : Nat → Nat) (i : Nat) :
    rangeSum a i i = a i := by
  simp [rangeSum, rangeSumLen]

theorem rangeSum_split (a : Nat → Nat) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid < hi) :
    rangeSum a lo hi = rangeSum a lo mid + rangeSum a (mid + 1) hi := by
  have hlo_hi : lo ≤ hi := by omega
  have hmid1_hi : mid + 1 ≤ hi := by omega
  simp only [rangeSum, hlo_hi, h1, hmid1_hi, ↓reduceIte]
  have hlen : hi - lo + 1 = (mid - lo + 1) + (hi - (mid + 1) + 1) := by omega
  rw [hlen, rangeSumLen_add]
  have hstart : lo + (mid - lo + 1) = mid + 1 := by omega
  rw [hstart]

theorem rangeSumLen_congr {a b : Nat → Nat} {lo len : Nat}
    (h : ∀ i, lo ≤ i → i < lo + len → a i = b i) :
    rangeSumLen a lo len = rangeSumLen b lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih =>
    simp only [rangeSumLen]
    rw [h lo (Nat.le_refl _) (by omega)]
    rw [ih (fun i hi1 hi2 => h i (by omega) (by omega))]

theorem rangeSum_update_out (a : Nat → Nat) {idx val lo hi : Nat}
    (hout : idx < lo ∨ hi < idx) :
    rangeSum (updateFn a idx val) lo hi = rangeSum a lo hi := by
  unfold rangeSum
  by_cases hle : lo ≤ hi
  · simp only [hle, ↓reduceIte]
    apply rangeSumLen_congr
    intro i hi1 hi2
    have hne : i ≠ idx := by omega
    simp [updateFn, hne]
  · simp only [hle, ↓reduceIte]

/-! ### Part 2: `build` Correctness -/

/-- Any valid segment tree stores `rangeSum a lo hi` at its root. -/
theorem valid_nodeSum {a : Nat → Nat} {lo hi : Nat} {t : SegTree}
    (hv : Valid a lo hi t) : nodeSum t = rangeSum a lo hi := by
  cases t with
  | leaf idx val =>
    rcases hv with ⟨rfl, rfl, rfl⟩
    simp [nodeSum, rangeSum_singleton]
  | node l r s left right =>
    rcases hv with ⟨_, _, _, hs, _, _⟩
    exact hs

/-- **Theorem 1 (`build` Correctness):** For `lo ≤ hi`, `build a lo hi` satisfies `Valid a lo hi`
    and its root stores `rangeSum a lo hi`. -/
theorem build_valid (a : Nat → Nat) (lo hi : Nat) (hle : lo ≤ hi) :
    Valid a lo hi (build a lo hi) := by
  fun_induction build a lo hi with
  | case1 lo hi hlt mid left right ih_l ih_r =>
    have hl : Valid a lo mid left := ih_l (by omega)
    have hr : Valid a (mid + 1) hi right := ih_r (by omega)
    refine ⟨hlt, rfl, rfl, ?_, hl, hr⟩
    rw [valid_nodeSum hl, valid_nodeSum hr]
    exact (rangeSum_split a (by omega) (by omega)).symm
  | case2 lo hi hnot =>
    have heq : lo = hi := by omega
    exact ⟨heq, rfl, rfl⟩

theorem build_nodeSum (a : Nat → Nat) (lo hi : Nat) (hle : lo ≤ hi) :
    nodeSum (build a lo hi) = rangeSum a lo hi :=
  valid_nodeSum (build_valid a lo hi hle)

/-! ### Part 3: Range-Sum `query` Correctness -/

/-- General specification of `query ql qr t` for any overlap with `[lo, hi]`. -/
theorem query_spec {a : Nat → Nat} {lo hi : Nat} {t : SegTree}
    (hv : Valid a lo hi t) (ql qr : Nat) :
    query ql qr t =
      if max lo ql ≤ min hi qr then rangeSum a (max lo ql) (min hi qr) else 0 := by
  induction t generalizing lo hi with
  | leaf idx val =>
    rcases hv with ⟨rfl, rfl, rfl⟩
    simp only [query]
    by_cases hin : ql ≤ idx ∧ idx ≤ qr
    · have hmax : max idx ql = idx := by omega
      have hmin : min idx qr = idx := by omega
      rw [hmax, hmin]
      simp [hin, rangeSum_singleton]
    · have hnot : ¬ (max idx ql ≤ min idx qr) := by omega
      simp only [hin, ↓reduceIte, hnot]
  | node l r s left right ihl ihr =>
    rcases hv with ⟨hlt, rfl, rfl, rfl, hvl, hvr⟩
    simp only [query]
    by_cases hdisj : qr < l ∨ r < ql
    · have hnot : ¬ (max l ql ≤ min r qr) := by omega
      simp only [hdisj, ↓reduceIte, hnot]
    · simp only [hdisj, ↓reduceIte]
      by_cases hcov : ql ≤ l ∧ r ≤ qr
      · have hmax : max l ql = l := by omega
        have hmin : min r qr = r := by omega
        have hlr : l ≤ r := by omega
        rw [hmax, hmin]
        simp [hcov, hlr]
      · simp only [hcov, ↓reduceIte]
        rw [ihl hvl, ihr hvr]
        by_cases hlo_qr : max l ql ≤ min r qr
        · simp only [hlo_qr, ↓reduceIte]
          by_cases hleft_in : max l ql ≤ min ((l + r) / 2) qr
          · by_cases hright_in : max ((l + r) / 2 + 1) ql ≤ min r qr
            · simp only [hleft_in, hright_in, ↓reduceIte]
              have h1 : max l ql ≤ (l + r) / 2 := by omega
              have h2 : (l + r) / 2 < min r qr := by omega
              have hm1 : min ((l + r) / 2) qr = (l + r) / 2 := by omega
              have hm2 : max ((l + r) / 2 + 1) ql = (l + r) / 2 + 1 := by omega
              rw [hm1, hm2]
              exact (rangeSum_split a h1 h2).symm
            · simp only [hleft_in, hright_in, ↓reduceIte, Nat.add_zero]
              have hm : min ((l + r) / 2) qr = min r qr := by omega
              rw [hm]
          · have hright_in : max ((l + r) / 2 + 1) ql ≤ min r qr := by omega
            simp only [hleft_in, hright_in, ↓reduceIte, Nat.zero_add]
            have hm : max ((l + r) / 2 + 1) ql = max l ql := by omega
            rw [hm]
        · have hleft_out : ¬ (max l ql ≤ min ((l + r) / 2) qr) := by omega
          have hright_out : ¬ (max ((l + r) / 2 + 1) ql ≤ min r qr) := by omega
          simp only [hlo_qr, hleft_out, hright_out, ↓reduceIte]

/-- **Theorem 2 (`query` Correctness):** For any valid segment tree over `[lo, hi]` and any
    subrange `[ql, qr] ⊆ [lo, hi]` (`lo ≤ ql ≤ qr ≤ hi`), `query ql qr t = rangeSum a ql qr`. -/
theorem query_correct {a : Nat → Nat} {lo hi : Nat} {t : SegTree}
    (hv : Valid a lo hi t) {ql qr : Nat} (h1 : lo ≤ ql) (h2 : ql ≤ qr) (h3 : qr ≤ hi) :
    query ql qr t = rangeSum a ql qr := by
  rw [query_spec hv ql qr]
  have hmax : max lo ql = ql := by omega
  have hmin : min hi qr = qr := by omega
  rw [hmax, hmin]
  simp only [h2, ↓reduceIte]

/-! ### Part 4: Point `update` Correctness -/

/-- If `idx` lies outside `[lo, hi]`, `Valid a lo hi t` transfers unchanged to `updateFn a idx val`. -/
theorem valid_update_out {a : Nat → Nat} {lo hi idx val : Nat} {t : SegTree}
    (hv : Valid a lo hi t) (hout : idx < lo ∨ hi < idx) :
    Valid (updateFn a idx val) lo hi t := by
  induction t generalizing lo hi with
  | leaf i v =>
    rcases hv with ⟨rfl, rfl, rfl⟩
    have hne : i ≠ idx := by omega
    exact ⟨rfl, rfl, by simp [updateFn, hne]⟩
  | node l r s left right ihl ihr =>
    rcases hv with ⟨hlt, rfl, rfl, rfl, hvl, hvr⟩
    refine ⟨hlt, rfl, rfl, ?_, ihl hvl (by omega), ihr hvr (by omega)⟩
    exact (rangeSum_update_out a hout).symm

/-- **Theorem 3 (`update` Correctness):** Updating index `idx` to `val` preserves `Valid`
    with respect to the updated array `updateFn a idx val`. -/
theorem update_valid {a : Nat → Nat} {lo hi : Nat} {t : SegTree}
    (hv : Valid a lo hi t) (idx val : Nat) :
    Valid (updateFn a idx val) lo hi (update idx val t) := by
  induction t generalizing lo hi with
  | leaf i v =>
    rcases hv with ⟨rfl, rfl, rfl⟩
    simp only [update]
    by_cases heq : idx = i
    · subst heq
      simp [Valid, updateFn]
    · simp only [heq, ↓reduceIte, Valid, updateFn]
      have hne : i ≠ idx := Ne.symm heq
      simp [hne]
  | node l r s left right ihl ihr =>
    rcases hv with ⟨hlt, rfl, rfl, hs, hvl, hvr⟩
    simp only [update]
    by_cases hout : idx < l ∨ r < idx
    · simp only [hout, ↓reduceIte]
      exact valid_update_out ⟨hlt, rfl, rfl, hs, hvl, hvr⟩ hout
    · simp only [hout, ↓reduceIte]
      by_cases hleft : idx ≤ (l + r) / 2
      · simp only [hleft, ↓reduceIte]
        have hvl' : Valid (updateFn a idx val) l ((l + r) / 2) (update idx val left) :=
          ihl hvl
        have hvr' : Valid (updateFn a idx val) ((l + r) / 2 + 1) r right :=
          valid_update_out hvr (by omega)
        refine ⟨hlt, rfl, rfl, ?_, hvl', hvr'⟩
        rw [valid_nodeSum hvl', valid_nodeSum hvr']
        exact (rangeSum_split (updateFn a idx val) (by omega) (by omega)).symm
      · simp only [hleft, ↓reduceIte]
        have hvl' : Valid (updateFn a idx val) l ((l + r) / 2) left :=
          valid_update_out hvl (by omega)
        have hvr' : Valid (updateFn a idx val) ((l + r) / 2 + 1) r (update idx val right) :=
          ihr hvr
        refine ⟨hlt, rfl, rfl, ?_, hvl', hvr'⟩
        rw [valid_nodeSum hvl', valid_nodeSum hvr']
        exact (rangeSum_split (updateFn a idx val) (by omega) (by omega)).symm

/-! ### Part 5: Logarithmic Height Bound -/

/-- If the range length `hi - lo + 1 ≤ 2 ^ k`, then `height (build a lo hi) ≤ k + 1`. -/
theorem build_height_le_of_le_pow2 (a : Nat → Nat) (lo hi k : Nat)
    (hle : lo ≤ hi) (hpow : hi - lo + 1 ≤ 2 ^ k) :
    height (build a lo hi) ≤ k + 1 := by
  induction k generalizing lo hi with
  | zero =>
    have heq : lo = hi := by simp at hpow; omega
    subst heq
    unfold build
    simp [height]
  | succ k ih =>
    unfold build
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, height]
      have hpow_split : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ]; omega
      have hleft : height (build a lo ((lo + hi) / 2)) ≤ k + 1 :=
        ih lo ((lo + hi) / 2) (by omega) (by omega)
      have hright : height (build a ((lo + hi) / 2 + 1) hi) ≤ k + 1 :=
        ih ((lo + hi) / 2 + 1) hi (by omega) (by omega)
      omega
    · simp only [hlt, ↓reduceIte, height]
      omega

/-- **Theorem 4 (Logarithmic Height Bound):** For any non-empty range `[lo, hi]` of length
    `n = hi - lo + 1`, `height (build a lo hi) ≤ Nat.log2 n + 2`. -/
theorem build_height_log2 (a : Nat → Nat) (lo hi : Nat) (hle : lo ≤ hi) :
    height (build a lo hi) ≤ Nat.log2 (hi - lo + 1) + 2 := by
  have hpos : hi - lo + 1 ≠ 0 := by omega
  have hlt : hi - lo + 1 < 2 ^ (Nat.log2 (hi - lo + 1) + 1) :=
    (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
  exact build_height_le_of_le_pow2 a lo hi (Nat.log2 (hi - lo + 1) + 1) hle (by omega)

end Algorithms.SegmentTreeRangeQuery

#print axioms Algorithms.SegmentTreeRangeQuery.build_valid
#print axioms Algorithms.SegmentTreeRangeQuery.build_nodeSum
#print axioms Algorithms.SegmentTreeRangeQuery.query_spec
#print axioms Algorithms.SegmentTreeRangeQuery.query_correct
#print axioms Algorithms.SegmentTreeRangeQuery.update_valid
#print axioms Algorithms.SegmentTreeRangeQuery.build_height_le_of_le_pow2
#print axioms Algorithms.SegmentTreeRangeQuery.build_height_log2
