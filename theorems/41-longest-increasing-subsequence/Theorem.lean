namespace Algorithms.LongestIncreasingSubsequence

/-- `Subseq sub xs` holds when `sub` is a (not necessarily contiguous) subsequence of `xs`. -/
inductive Subseq : List Int → List Int → Prop where
  | nil : Subseq [] []
  | skip {a : Int} {sub xs : List Int} : Subseq sub xs → Subseq sub (a :: xs)
  | take {a : Int} {sub xs : List Int} : Subseq sub xs → Subseq (a :: sub) (a :: xs)

theorem subseq_nil_left : ∀ xs : List Int, Subseq [] xs
  | [] => Subseq.nil
  | _ :: xs => Subseq.skip (subseq_nil_left xs)

theorem subseq_append_right {sub xs : List Int} (x : Int) (h : Subseq sub xs) :
    Subseq sub (xs ++ [x]) := by
  induction h with
  | nil => exact Subseq.skip Subseq.nil
  | skip _ ih => exact Subseq.skip ih
  | take _ ih => exact Subseq.take ih

theorem subseq_snoc {sub xs : List Int} (x : Int) (h : Subseq sub xs) :
    Subseq (sub ++ [x]) (xs ++ [x]) := by
  induction h with
  | nil => exact Subseq.take Subseq.nil
  | skip _ ih => exact Subseq.skip ih
  | take _ ih => exact Subseq.take ih

theorem subseq_of_append_singleton :
    ∀ {sub xs : List Int} {x : Int},
      Subseq sub (xs ++ [x]) →
      Subseq sub xs ∨ ∃ sub', Subseq sub' xs ∧ sub = sub' ++ [x]
  | [], [], _, _ => Or.inl Subseq.nil
  | a :: sub, [], x, h => by
    cases h with
    | skip h' => cases h'
    | take h' =>
      cases h'
      exact Or.inr ⟨[], Subseq.nil, rfl⟩
  | sub, y :: xs, x, h => by
    simp only [List.cons_append] at h
    cases h with
    | skip h' =>
      rcases subseq_of_append_singleton h' with h1 | ⟨sub', hsub', rfl⟩
      · exact Or.inl (Subseq.skip h1)
      · exact Or.inr ⟨sub', Subseq.skip hsub', rfl⟩
    | take h' =>
      rcases subseq_of_append_singleton h' with h1 | ⟨sub', hsub', rfl⟩
      · exact Or.inl (Subseq.take h1)
      · exact Or.inr ⟨y :: sub', Subseq.take hsub', rfl⟩

/-- `StrictlyInc xs` holds when `xs` is strictly increasing. -/
inductive StrictlyInc : List Int → Prop where
  | nil : StrictlyInc []
  | single (x : Int) : StrictlyInc [x]
  | cons {x y : Int} {rest : List Int} :
      x < y → StrictlyInc (y :: rest) → StrictlyInc (x :: y :: rest)

/-- `NonInc xs` holds when `xs` is non-increasing (`x₁ ≥ x₂ ≥ ...`). -/
inductive NonInc : List Int → Prop where
  | nil : NonInc []
  | single (x : Int) : NonInc [x]
  | cons {x y : Int} {rest : List Int} :
      y ≤ x → NonInc (y :: rest) → NonInc (x :: y :: rest)

/-- Strictly increasing subsequence of `xs`. -/
def IsIncSubseq (sub xs : List Int) : Prop :=
  Subseq sub xs ∧ StrictlyInc sub

/-- Non-increasing subsequence of `xs`. -/
def IsNonIncSubseq (sub xs : List Int) : Prop :=
  Subseq sub xs ∧ NonInc sub

theorem strictlyInc_of_append_singleton {sub : List Int} {x : Int}
    (h : StrictlyInc (sub ++ [x])) :
    StrictlyInc sub ∧ ∀ y, y ∈ sub → y < x := by
  induction sub with
  | nil =>
    exact ⟨StrictlyInc.nil, fun _ hy => nomatch hy⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      cases h with
      | cons hax _ =>
        refine ⟨StrictlyInc.single a, ?_⟩
        intro y hy
        cases hy with
        | head => exact hax
        | tail _ hy' => cases hy'
    | cons b bs =>
      simp only [List.cons_append] at h
      cases h with
      | cons hab htail =>
        obtain ⟨hinc_tail, hlt_tail⟩ := ih htail
        refine ⟨StrictlyInc.cons hab hinc_tail, ?_⟩
        intro y hy
        cases hy with
        | head =>
          have hbx := hlt_tail b (List.Mem.head bs)
          omega
        | tail _ hy' => exact hlt_tail y hy'

theorem strictlyInc_snoc {sub : List Int} {x : Int}
    (hinc : StrictlyInc sub) (hlt : ∀ y, y ∈ sub → y < x) :
    StrictlyInc (sub ++ [x]) := by
  induction hinc with
  | nil => exact StrictlyInc.single x
  | single a =>
    exact StrictlyInc.cons (hlt a (List.Mem.head [])) (StrictlyInc.single x)
  | @cons a b rest hab _ ih =>
    have hlt_rest : ∀ y, y ∈ b :: rest → y < x :=
      fun y hy => hlt y (List.Mem.tail a hy)
    exact StrictlyInc.cons hab (ih hlt_rest)

theorem nonInc_append_pair {top x : Int} (hxtop : x ≤ top) :
    ∀ {l : List Int}, NonInc (l ++ [top]) → NonInc (l ++ [top, x])
  | [], _ => NonInc.cons hxtop (NonInc.single x)
  | [a], hni => by
    simp only [List.cons_append, List.nil_append] at hni ⊢
    cases hni with
    | cons hta _ =>
      exact NonInc.cons hta (NonInc.cons hxtop (NonInc.single x))
  | a :: b :: bs, hni => by
    simp only [List.cons_append] at hni ⊢
    cases hni with
    | cons hba htail =>
      exact NonInc.cons hba (nonInc_append_pair (l := b :: bs) hxtop htail)

theorem nonInc_snoc_of_le_last :
    ∀ {p : List Int} {x : Int},
      NonInc p.reverse →
      (∀ top, p.head? = some top → x ≤ top) →
      NonInc (x :: p).reverse
  | [], x, _, _ => by
    simpa using NonInc.single x
  | top :: rest, x, hni, hle => by
    have hxtop : x ≤ top := hle top rfl
    have hrev : (x :: top :: rest).reverse = rest.reverse ++ [top, x] := by
      simp [List.reverse_cons, List.append_assoc]
    have hprev : (top :: rest).reverse = rest.reverse ++ [top] := by
      simp [List.reverse_cons]
    rw [hrev]
    rw [hprev] at hni
    exact nonInc_append_pair hxtop hni

/--
`IsNonIncDecomp piles xs` holds when `xs` is partitioned in arrival order into non-increasing
piles `piles` (each pile stored top-first, so `p.reverse` is a non-increasing subsequence of `xs`).
-/
inductive IsNonIncDecomp : List (List Int) → List Int → Prop where
  | nil (n : Nat) : IsNonIncDecomp (List.replicate n []) []
  | snoc_existing {piles : List (List Int)} {xs : List Int} {idx : Nat} {p : List Int} (x : Int) :
      IsNonIncDecomp piles xs →
      idx < piles.length →
      piles[idx]? = some p →
      (∀ top, p.head? = some top → x ≤ top) →
      IsNonIncDecomp (piles.set idx (x :: p)) (xs ++ [x])
  | snoc_new {piles : List (List Int)} {xs : List Int} (x : Int) :
      IsNonIncDecomp piles xs →
      IsNonIncDecomp (piles ++ [[x]]) (xs ++ [x])

/-- Sum of lengths of a list of piles. -/
def totalLength : List (List Int) → Nat
  | [] => 0
  | p :: ps => p.length + totalLength ps

theorem totalLength_replicate_nil : ∀ n : Nat, totalLength (List.replicate n []) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, totalLength, List.length_nil, Nat.zero_add]
    exact totalLength_replicate_nil n

theorem totalLength_append :
    ∀ (ps qs : List (List Int)), totalLength (ps ++ qs) = totalLength ps + totalLength qs
  | [], qs => by simp [totalLength]
  | p :: ps, qs => by
    simp only [List.cons_append, totalLength]
    rw [totalLength_append ps qs]
    omega

theorem totalLength_set_cons :
    ∀ (ps : List (List Int)) (idx : Nat) (p : List Int) (x : Int),
      ps[idx]? = some p →
      totalLength (ps.set idx (x :: p)) = totalLength ps + 1
  | [], _, _, _, h => by simp at h
  | q :: qs, 0, p, x, h => by
    simp only [List.getElem?_cons_zero] at h
    have hqp : q = p := Option.some.inj h
    subst hqp
    simp only [List.set_cons_zero, totalLength, List.length_cons]
    omega
  | q :: qs, idx + 1, p, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, totalLength]
    rw [totalLength_set_cons qs idx p x h]
    omega

theorem isNonIncDecomp_totalLength {piles : List (List Int)} {xs : List Int}
    (h : IsNonIncDecomp piles xs) :
    totalLength piles = xs.length := by
  induction h with
  | nil n =>
    simp [totalLength_replicate_nil]
  | snoc_existing x _ _ hget _ ih =>
    rw [totalLength_set_cons _ _ _ _ hget, ih, List.length_append, List.length_singleton]
  | snoc_new x _ ih =>
    rw [totalLength_append, ih]
    simp [totalLength]

theorem getElem?_set_eq {α : Type u} :
    ∀ (l : List α) (i : Nat) (v : α), i < l.length → (l.set i v)[i]? = some v
  | [], _, _, h => by simp at h
  | _ :: _, 0, v, _ => by simp
  | _ :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.getElem?_cons_succ]
    exact getElem?_set_eq xs i v (by simpa using h)

theorem getElem?_set_ne {α : Type u} :
    ∀ (l : List α) (i j : Nat) (v : α), i ≠ j → (l.set i v)[j]? = l[j]?
  | [], _, _, _, _ => by simp
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => by simp
  | _ :: _, _ + 1, 0, _, _ => by simp
  | _ :: xs, i + 1, j + 1, v, h => by
    simp only [List.set_cons_succ, List.getElem?_cons_succ]
    exact getElem?_set_ne xs i j v (fun heq => h (congrArg Nat.succ heq))

theorem isNonIncDecomp_piles_nonIncSubseq {piles : List (List Int)} {xs : List Int}
    (h : IsNonIncDecomp piles xs) :
    ∀ p, p ∈ piles → IsNonIncSubseq p.reverse xs := by
  induction h with
  | nil n =>
    intro p hp
    have hnil : p = [] := by
      rw [List.mem_replicate] at hp
      exact hp.2
    subst hnil
    exact ⟨Subseq.nil, NonInc.nil⟩
  | @snoc_existing piles xs idx p0 x _ hlt hget hle ih =>
    intro q hq
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hq
    rw [List.length_set] at hj_lt
    have hget_j : (piles.set idx (x :: p0))[j]? = some q := by
      rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj_lt), hj_eq]
    by_cases hji : idx = j
    · subst hji
      rw [getElem?_set_eq piles idx (x :: p0) hlt] at hget_j
      have hqeq : x :: p0 = q := Option.some.inj hget_j
      subst hqeq
      have hp0_mem : p0 ∈ piles := List.mem_of_getElem? hget
      have ⟨hsub, hni⟩ := ih p0 hp0_mem
      refine ⟨?_, nonInc_snoc_of_le_last hni hle⟩
      rw [List.reverse_cons]
      exact subseq_snoc x hsub
    · rw [getElem?_set_ne piles idx j (x :: p0) hji] at hget_j
      have hq_mem : q ∈ piles := List.mem_of_getElem? hget_j
      have ⟨hsub, hni⟩ := ih q hq_mem
      exact ⟨subseq_append_right x hsub, hni⟩
  | @snoc_new _ xs' x _ ih =>
    intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq_old | hq_new
    · have ⟨hsub, hni⟩ := ih q hq_old
      exact ⟨subseq_append_right x hsub, hni⟩
    · simp only [List.mem_singleton] at hq_new
      subst hq_new
      refine ⟨?_, NonInc.single x⟩
      have hsnoc := subseq_snoc x (subseq_nil_left xs')
      simpa using hsnoc

/-- Duplicate-free predicate on lists of natural numbers. -/
def Nodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nodup xs

theorem nodup_append_singleton {l : List Nat} {x : Nat} (hnd : Nodup l) (hnot : x ∉ l) :
    Nodup (l ++ [x]) := by
  induction l with
  | nil => exact ⟨(fun h => nomatch h), trivial⟩
  | cons a as ih =>
    simp only [List.cons_append, Nodup]
    refine ⟨?_, ih hnd.2 (fun h => hnot (List.Mem.tail a h))⟩
    intro hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ha | hax
    · exact hnd.1 ha
    · subst hax
      exact hnot (List.Mem.head as)

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseNat x ys

theorem mem_of_mem_eraseNat {x y : Nat} {l : List Nat} (hy : y ∈ eraseNat x l) : y ∈ l := by
  induction l with
  | nil => simp [eraseNat] at hy
  | cons a as ih =>
    simp only [eraseNat] at hy
    split at hy
    · exact List.Mem.tail a hy
    · cases hy with
      | head => exact List.Mem.head as
      | tail _ hy' => exact List.Mem.tail a (ih hy')

theorem nodup_eraseNat {x : Nat} {l : List Nat} (hnd : Nodup l) : Nodup (eraseNat x l) := by
  induction l with
  | nil => trivial
  | cons a as ih =>
    simp only [eraseNat]
    split
    · exact hnd.2
    · exact ⟨fun h => hnd.1 (mem_of_mem_eraseNat h), ih hnd.2⟩

theorem length_eraseNat_of_mem {x : Nat} {l : List Nat} (hx : x ∈ l) :
    (eraseNat x l).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [eraseNat]
    cases hx with
    | head => simp
    | tail _ hx' =>
      split
      · simp
      · simp only [List.length_cons]
        have h := ih hx'
        omega

/-- Pigeonhole principle: a duplicate-free list of naturals `< n` has length `≤ n`. -/
theorem nodup_length_le :
    ∀ (n : Nat) (l : List Nat), Nodup l → (∀ x, x ∈ l → x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => by
    have h := hlt x (List.Mem.head _)
    omega
  | n + 1, l, hnd, hlt => by
    by_cases hn : n ∈ l
    · have hlen := length_eraseNat_of_mem hn
      have hnd' := nodup_eraseNat (x := n) hnd
      have hlt' : ∀ x, x ∈ eraseNat n l → x < n := by
        intro x hx
        have hxl : x ∈ l := mem_of_mem_eraseNat hx
        have hxlt : x < n + 1 := hlt x hxl
        have hxne : x ≠ n := by
          intro heq
          subst heq
          clear hlen hnd' hlt hxl hxlt hn
          induction l with
          | nil => simp [eraseNat] at hx
          | cons a as ih =>
            simp only [eraseNat] at hx
            split at hx
            · rename_i han
              subst han
              exact hnd.1 hx
            · rename_i han
              cases hx with
              | head => exact han rfl
              | tail _ hx' => exact ih hnd.2 hx'
        omega
      have ih := nodup_length_le n (eraseNat n l) hnd' hlt'
      omega
    · have hlt' : ∀ x, x ∈ l → x < n := by
        intro x hx
        have hxlt := hlt x hx
        have hxne : x ≠ n := fun heq => hn (heq ▸ hx)
        omega
      have ih := nodup_length_le n l hnd hlt'
      omega

/--
Core witness for Weak Duality: for any strictly increasing subsequence `sub` of `xs`
and any non-increasing pile decomposition `piles` of `xs`, each element `y` of `sub`
maps to a distinct pile index `idx < piles.length` whose current top card is `≤ y`.
-/
theorem weak_duality_witness {piles : List (List Int)} {xs : List Int}
    (hdec : IsNonIncDecomp piles xs) :
    ∀ sub, IsIncSubseq sub xs →
      ∃ pairs : List (Int × Nat),
        pairs.length = sub.length ∧
        Nodup (pairs.map Prod.snd) ∧
        (∀ y idx, (y, idx) ∈ pairs →
          y ∈ sub ∧
          idx < piles.length ∧
          ∃ p top, piles[idx]? = some p ∧ p.head? = some top ∧ top ≤ y) := by
  induction hdec with
  | nil n =>
    intro sub ⟨hsub, _⟩
    cases hsub
    exact ⟨[], rfl, trivial, fun _ _ h => nomatch h⟩
  | @snoc_existing piles xs idx p0 x _ hlt hget hle ih =>
    intro sub ⟨hsub, hinc⟩
    rcases subseq_of_append_singleton hsub with hsub_old | ⟨sub', hsub', rfl⟩
    · obtain ⟨pairs, hlen, hnd, hprop⟩ := ih sub ⟨hsub_old, hinc⟩
      refine ⟨pairs, hlen, hnd, ?_⟩
      intro y j hyj
      obtain ⟨hy_mem, hj_lt, p, top, hget_j, hhead_j, htop_le⟩ := hprop y j hyj
      refine ⟨hy_mem, by rw [List.length_set]; exact hj_lt, ?_⟩
      by_cases hji : idx = j
      · subst hji
        rw [hget] at hget_j
        have hp_eq : p0 = p := Option.some.inj hget_j
        subst hp_eq
        refine ⟨x :: p0, x, getElem?_set_eq piles idx (x :: p0) hlt, rfl, ?_⟩
        have hxtop : x ≤ top := hle top hhead_j
        omega
      · exact ⟨p, top, by rw [getElem?_set_ne piles idx j (x :: p0) hji]; exact hget_j,
          hhead_j, htop_le⟩
    · obtain ⟨hinc', hlt'⟩ := strictlyInc_of_append_singleton hinc
      obtain ⟨pairs, hlen, hnd, hprop⟩ := ih sub' ⟨hsub', hinc'⟩
      have hidx_not_mem : idx ∉ pairs.map Prod.snd := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨y, j⟩, hyj, hj_eq⟩ := hmem
        dsimp only at hj_eq
        rw [← hj_eq] at hget
        obtain ⟨hy_mem, _, p, top, hget_j, hhead_j, htop_le⟩ := hprop y j hyj
        rw [hget] at hget_j
        have hp_eq : p0 = p := Option.some.inj hget_j
        subst hp_eq
        have hxtop : x ≤ top := hle top hhead_j
        have hyx : y < x := hlt' y hy_mem
        omega
      refine ⟨pairs ++ [(x, idx)], ?_, ?_, ?_⟩
      · simp [hlen]
      · rw [List.map_append]
        exact nodup_append_singleton hnd hidx_not_mem
      · intro y j hyj
        rw [List.mem_append, List.mem_singleton] at hyj
        rcases hyj with hyj_old | heq
        · obtain ⟨hy_mem, hj_lt, p, top, hget_j, hhead_j, htop_le⟩ := hprop y j hyj_old
          refine ⟨List.mem_append_left [x] hy_mem, by rw [List.length_set]; exact hj_lt, ?_⟩
          by_cases hji : idx = j
          · subst hji
            have hin : idx ∈ pairs.map Prod.snd := by
              rw [List.mem_map]
              exact ⟨(y, idx), hyj_old, rfl⟩
            exact absurd hin hidx_not_mem
          · exact ⟨p, top, by rw [getElem?_set_ne piles idx j (x :: p0) hji]; exact hget_j,
              hhead_j, htop_le⟩
        · injection heq with hyx hji
          rw [hyx, hji]
          refine ⟨List.mem_append_right sub' (List.Mem.head []),
            by rw [List.length_set]; exact hlt,
            x :: p0, x, getElem?_set_eq piles idx (x :: p0) hlt, rfl, Int.le_refl x⟩
  | @snoc_new piles xs x _ ih =>
    intro sub ⟨hsub, hinc⟩
    rcases subseq_of_append_singleton hsub with hsub_old | ⟨sub', hsub', rfl⟩
    · obtain ⟨pairs, hlen, hnd, hprop⟩ := ih sub ⟨hsub_old, hinc⟩
      refine ⟨pairs, hlen, hnd, ?_⟩
      intro y j hyj
      obtain ⟨hy_mem, hj_lt, p, top, hget_j, hhead_j, htop_le⟩ := hprop y j hyj
      refine ⟨hy_mem, by simp; omega, p, top, ?_, hhead_j, htop_le⟩
      rw [List.getElem?_append_left hj_lt]
      exact hget_j
    · obtain ⟨hinc', _⟩ := strictlyInc_of_append_singleton hinc
      obtain ⟨pairs, hlen, hnd, hprop⟩ := ih sub' ⟨hsub', hinc'⟩
      have hnew_not_mem : piles.length ∉ pairs.map Prod.snd := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨y, j⟩, hyj, hj_eq⟩ := hmem
        dsimp only at hj_eq
        obtain ⟨_, hj_lt, _⟩ := hprop y j hyj
        omega
      refine ⟨pairs ++ [(x, piles.length)], ?_, ?_, ?_⟩
      · simp [hlen]
      · rw [List.map_append]
        exact nodup_append_singleton hnd hnew_not_mem
      · intro y j hyj
        rw [List.mem_append, List.mem_singleton] at hyj
        rcases hyj with hyj_old | heq
        · obtain ⟨hy_mem, hj_lt, p, top, hget_j, hhead_j, htop_le⟩ := hprop y j hyj_old
          refine ⟨List.mem_append_left [x] hy_mem, by simp; omega, p, top, ?_, hhead_j, htop_le⟩
          rw [List.getElem?_append_left hj_lt]
          exact hget_j
        · injection heq with hyx hji
          rw [hyx, hji]
          refine ⟨List.mem_append_right sub' (List.Mem.head []), by simp,
            [x], x, ?_, rfl, Int.le_refl x⟩
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp

/--
Weak Duality: no strictly increasing subsequence of `xs` can have length exceeding
the number of piles in any non-increasing pile decomposition of `xs`.
-/
theorem weak_duality {piles : List (List Int)} {xs sub : List Int}
    (hdec : IsNonIncDecomp piles xs) (hinc : IsIncSubseq sub xs) :
    sub.length ≤ piles.length := by
  obtain ⟨pairs, hlen, hnd, hprop⟩ := weak_duality_witness hdec sub hinc
  have hbound : ∀ i, i ∈ pairs.map Prod.snd → i < piles.length := by
    intro i hi
    rw [List.mem_map] at hi
    obtain ⟨⟨y, j⟩, hyj, hjeq⟩ := hi
    dsimp only at hjeq
    subst hjeq
    exact (hprop y j hyj).2.1
  have hle := nodup_length_le piles.length (pairs.map Prod.snd) hnd hbound
  simpa [hlen] using hle

/-- Greedy leftmost-pile placement step of Patience Sorting. -/
def patiencePlace (x : Int) : List (List Int) → List (List Int)
  | [] => [[x]]
  | [] :: ps => [x] :: ps
  | (t :: rest) :: ps =>
      if x ≤ t then
        (x :: t :: rest) :: ps
      else
        (t :: rest) :: patiencePlace x ps

def patiencePilesAux (piles : List (List Int)) : List Int → List (List Int)
  | [] => piles
  | x :: xs => patiencePilesAux (patiencePlace x piles) xs

/-- Patience Sorting algorithm: greedily places each element onto the leftmost valid pile. -/
def patiencePiles (xs : List Int) : List (List Int) :=
  patiencePilesAux [] xs

/--
Patience Sorting with explicit back-pointer chains: each pile stores `(cards, chain)`
where `chain` is the strictly increasing subsequence formed by following back-pointers
from the top card of the pile leftward.
-/
def patiencePlaceChain (x : Int) (prevChain : List Int) :
    List (List Int × List Int) → List (List Int × List Int)
  | [] => [([x], prevChain ++ [x])]
  | ([], _) :: ps => ([x], prevChain ++ [x]) :: ps
  | (t :: rest, ch) :: ps =>
      if x ≤ t then
        (x :: t :: rest, prevChain ++ [x]) :: ps
      else
        (t :: rest, ch) :: patiencePlaceChain x ch ps

def patienceChainsAux (state : List (List Int × List Int)) :
    List Int → List (List Int × List Int)
  | [] => state
  | x :: xs => patienceChainsAux (patiencePlaceChain x [] state) xs

def patienceChains (xs : List Int) : List (List Int × List Int) :=
  patienceChainsAux [] xs

/-- Extract the back-pointer chain from the rightmost pile (or `[]` if there are no piles). -/
def lastChain : List (List Int × List Int) → List Int
  | [] => []
  | [(_, ch)] => ch
  | _ :: p :: ps => lastChain (p :: ps)

/-- Strictly increasing subsequence extracted from Patience Sorting back-pointers. -/
def patienceLIS (xs : List Int) : List Int :=
  lastChain (patienceChains xs)

theorem patiencePlaceChain_map_fst (x : Int) :
    ∀ (prevChain : List Int) (st : List (List Int × List Int)),
      (patiencePlaceChain x prevChain st).map Prod.fst = patiencePlace x (st.map Prod.fst)
  | _, [] => rfl
  | _, ([], _) :: _ => rfl
  | prevChain, (t :: rest, ch) :: ps => by
    simp only [patiencePlaceChain, List.map_cons, patiencePlace]
    split
    · rfl
    · simp only [List.map_cons]
      exact congrArg ((t :: rest) :: ·) (patiencePlaceChain_map_fst x ch ps)

theorem patienceChainsAux_map_fst :
    ∀ (xs : List Int) (st : List (List Int × List Int)),
      (patienceChainsAux st xs).map Prod.fst = patiencePilesAux (st.map Prod.fst) xs
  | [], _ => rfl
  | x :: xs, st => by
    simp only [patienceChainsAux, patiencePilesAux]
    rw [patienceChainsAux_map_fst xs (patiencePlaceChain x [] st),
        patiencePlaceChain_map_fst x [] st]

/-- The piles maintained by `patienceChains` coincide identically with `patiencePiles`. -/
theorem patienceChains_map_fst (xs : List Int) :
    (patienceChains xs).map Prod.fst = patiencePiles xs :=
  patienceChainsAux_map_fst xs []

/-- Helper: `patiencePlace x piles` either updates an existing valid pile or appends `[x]`. -/
theorem patiencePlace_decomp (x : Int) :
    ∀ (piles : List (List Int)),
      (∃ idx p, idx < piles.length ∧ piles[idx]? = some p ∧
        (∀ top, p.head? = some top → x ≤ top) ∧
        patiencePlace x piles = piles.set idx (x :: p)) ∨
      patiencePlace x piles = piles ++ [[x]]
  | [] => Or.inr rfl
  | [] :: ps =>
    Or.inl ⟨0, [], by simp, rfl, (fun _ h => nomatch h), rfl⟩
  | (t :: rest) :: ps => by
    simp only [patiencePlace]
    split
    · rename_i hle
      refine Or.inl ⟨0, t :: rest, by simp, rfl, ?_, rfl⟩
      intro top htop
      have heq : t = top := Option.some.inj htop
      subst heq
      exact hle
    · rcases patiencePlace_decomp x ps with ⟨idx, p, hlt, hget, hle, hset⟩ | happ
      · refine Or.inl ⟨idx + 1, p, by simp; omega, by simpa using hget, hle, ?_⟩
        simp [hset]
      · exact Or.inr (by simp [happ])

theorem patiencePilesAux_decomp :
    ∀ (rest pref : List Int) (piles : List (List Int)),
      IsNonIncDecomp piles pref →
      IsNonIncDecomp (patiencePilesAux piles rest) (pref ++ rest)
  | [], pref, piles, hdec => by
    simpa [patiencePilesAux] using hdec
  | x :: rest, pref, piles, hdec => by
    simp only [patiencePilesAux]
    have hstep : IsNonIncDecomp (patiencePlace x piles) (pref ++ [x]) := by
      rcases patiencePlace_decomp x piles with ⟨idx, p, hlt, hget, hle, hset⟩ | happ
      · rw [hset]
        exact IsNonIncDecomp.snoc_existing x hdec hlt hget hle
      · rw [happ]
        exact IsNonIncDecomp.snoc_new x hdec
    have hrec := patiencePilesAux_decomp rest (pref ++ [x]) (patiencePlace x piles) hstep
    simpa [List.append_assoc] using hrec

/-- `patiencePiles xs` is a valid non-increasing pile decomposition of `xs`. -/
theorem patiencePiles_isNonIncDecomp (xs : List Int) :
    IsNonIncDecomp (patiencePiles xs) xs := by
  have h := patiencePilesAux_decomp xs [] [] (IsNonIncDecomp.nil 0)
  simpa [patiencePiles] using h

/--
Chain invariant on a suffix of piles starting at offset `off`:
for every entry `(p, ch)` at local index `j`, `p` is non-empty with top `top`,
`ch` is a strictly increasing subsequence of `xs` of length `off + j + 1`,
and every element of `ch` is `≤ top`.
-/
def ChainInv (xs : List Int) (off : Nat) (st : List (List Int × List Int)) : Prop :=
  ∀ j p ch, st[j]? = some (p, ch) →
    ∃ top rest, p = top :: rest ∧
      IsIncSubseq ch xs ∧
      ch.length = off + j + 1 ∧
      ∀ y, y ∈ ch → y ≤ top

theorem chainInv_append_right {xs : List Int} {off : Nat} {st : List (List Int × List Int)}
    (x : Int) (h : ChainInv xs off st) : ChainInv (xs ++ [x]) off st := by
  intro j p ch hget
  obtain ⟨top, rest, hp, ⟨hsub, hinc⟩, hlen, hle⟩ := h j p ch hget
  exact ⟨top, rest, hp, ⟨subseq_append_right x hsub, hinc⟩, hlen, hle⟩

theorem chainInv_place_step (xs : List Int) (x : Int) :
    ∀ (off : Nat) (prevChain : List Int) (st : List (List Int × List Int)),
      IsIncSubseq prevChain xs →
      prevChain.length = off →
      (∀ y, y ∈ prevChain → y < x) →
      ChainInv xs off st →
      ChainInv (xs ++ [x]) off (patiencePlaceChain x prevChain st)
  | off, prevChain, [], hprev_inc, hprev_len, hprev_lt, _ => by
    intro j p ch hget
    cases j with
    | zero =>
      simp only [patiencePlaceChain, List.getElem?_cons_zero] at hget
      have heq : ([x], prevChain ++ [x]) = (p, ch) := Option.some.inj hget
      injection heq with hp hch
      subst hp
      subst hch
      refine ⟨x, [], rfl, ⟨subseq_snoc x hprev_inc.1, strictlyInc_snoc hprev_inc.2 hprev_lt⟩,
        by simp [hprev_len], ?_⟩
      intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy' | hyx
      · have hlt := hprev_lt y hy'
        omega
      · omega
    | succ j' =>
      simp [patiencePlaceChain] at hget
  | off, prevChain, ([], _) :: _, _, _, _, hinv => by
    obtain ⟨top, rest, hp, _⟩ := hinv 0 [] _ rfl
    cases hp
  | off, prevChain, (t :: rest, ch) :: ps, hprev_inc, hprev_len, hprev_lt, hinv => by
    simp only [patiencePlaceChain]
    have h0 := hinv 0 (t :: rest) ch rfl
    obtain ⟨top0, rest0, hp0, hch_inc, hch_len, hch_le⟩ := h0
    injection hp0 with ht0 _
    subst ht0
    have hps_inv : ChainInv xs (off + 1) ps := by
      intro j p' ch' hget
      obtain ⟨top', rest', hp', hinc', hlen', hle'⟩ := hinv (j + 1) p' ch' (by simpa using hget)
      exact ⟨top', rest', hp', hinc', by omega, hle'⟩
    split
    · rename_i hxt
      intro j p' ch' hget
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero] at hget
        have heq : (x :: t :: rest, prevChain ++ [x]) = (p', ch') := Option.some.inj hget
        injection heq with hp' hch'
        subst hp'
        subst hch'
        refine ⟨x, t :: rest, rfl,
          ⟨subseq_snoc x hprev_inc.1, strictlyInc_snoc hprev_inc.2 hprev_lt⟩,
          by simp [hprev_len], ?_⟩
        intro y hy
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy' | hyx
        · have hlt := hprev_lt y hy'
          omega
        · omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        have hps' := chainInv_append_right x hps_inv
        obtain ⟨top', rest', hp', hinc', hlen', hle'⟩ := hps' j' p' ch' hget
        exact ⟨top', rest', hp', hinc', by omega, hle'⟩
    · rename_i hnot
      have htx : t < x := by omega
      have hch_lt : ∀ y, y ∈ ch → y < x := by
        intro y hy
        have hyt := hch_le y hy
        omega
      have hrec := chainInv_place_step xs x (off + 1) ch ps hch_inc (by omega) hch_lt hps_inv
      intro j p' ch' hget
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero] at hget
        have heq : (t :: rest, ch) = (p', ch') := Option.some.inj hget
        injection heq with hp' hch'
        subst hp'
        subst hch'
        exact ⟨t, rest, rfl, ⟨subseq_append_right x hch_inc.1, hch_inc.2⟩, hch_len, hch_le⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        obtain ⟨top', rest', hp', hinc', hlen', hle'⟩ := hrec j' p' ch' hget
        exact ⟨top', rest', hp', hinc', by omega, hle'⟩

theorem patienceChainsAux_inv :
    ∀ (rest pref : List Int) (st : List (List Int × List Int)),
      ChainInv pref 0 st →
      ChainInv (pref ++ rest) 0 (patienceChainsAux st rest)
  | [], pref, st, hinv => by
    simpa [patienceChainsAux] using hinv
  | x :: rest, pref, st, hinv => by
    simp only [patienceChainsAux]
    have hstep := chainInv_place_step pref x 0 [] st
      ⟨subseq_nil_left pref, StrictlyInc.nil⟩ rfl (fun _ hy => nomatch hy) hinv
    have hrec := patienceChainsAux_inv rest (pref ++ [x]) (patiencePlaceChain x [] st) hstep
    simpa [List.append_assoc] using hrec

theorem lastChain_getElem? :
    ∀ (st : List (List Int × List Int)),
      st ≠ [] →
      ∃ p, st[st.length - 1]? = some (p, lastChain st)
  | [], h => absurd rfl h
  | [(p, ch)], _ => ⟨p, by simp [lastChain]⟩
  | _ :: p :: ps, _ => by
    have ih := lastChain_getElem? (p :: ps) (by simp)
    simpa [lastChain] using ih

/--
Patience-Sorting Exactness: the back-pointer chain extracted from `patiencePiles xs`
is a strictly increasing subsequence of `xs` whose length equals `(patiencePiles xs).length`.
-/
theorem patienceLIS_exact (xs : List Int) :
    IsIncSubseq (patienceLIS xs) xs ∧
    (patienceLIS xs).length = (patiencePiles xs).length := by
  have hinv : ChainInv xs 0 (patienceChains xs) := by
    have h := patienceChainsAux_inv xs [] [] (fun _ _ _ hget => by simp at hget)
    simpa [patienceChains] using h
  have hlen_map : (patienceChains xs).length = (patiencePiles xs).length := by
    rw [← patienceChains_map_fst xs, List.length_map]
  cases hst : patienceChains xs with
  | nil =>
    rw [hst] at hlen_map
    simp [patienceLIS, hst, lastChain, ← hlen_map]
    exact ⟨subseq_nil_left xs, StrictlyInc.nil⟩
  | cons entry rest =>
    have hne : patienceChains xs ≠ [] := by simp [hst]
    obtain ⟨p, hget⟩ := lastChain_getElem? (patienceChains xs) hne
    obtain ⟨_, _, _, hinc, hlen, _⟩ := hinv ((patienceChains xs).length - 1) p (lastChain (patienceChains xs)) hget
    have hpos : 0 < (patienceChains xs).length := by simp [hst]
    refine ⟨hinc, ?_⟩
    unfold patienceLIS
    omega

/--
Exact LIS Optimality & Dilworth-Type Duality:
`patienceLIS xs` is a longest strictly increasing subsequence of `xs`, and its length
equals the minimum number of piles in any non-increasing pile decomposition of `xs`.
-/
theorem patienceLIS_optimal (xs : List Int) :
    IsIncSubseq (patienceLIS xs) xs ∧
    (∀ sub, IsIncSubseq sub xs → sub.length ≤ (patienceLIS xs).length) ∧
    (∀ piles, IsNonIncDecomp piles xs → (patienceLIS xs).length ≤ piles.length) := by
  obtain ⟨hinc, hlen⟩ := patienceLIS_exact xs
  refine ⟨hinc, ?_, ?_⟩
  · intro sub hsub
    rw [hlen]
    exact weak_duality (patiencePiles_isNonIncDecomp xs) hsub
  · intro piles hdec
    exact weak_duality hdec hinc

/-- List pigeonhole lemma: if total length exceeds `piles.length * s`, some pile has length `> s`. -/
theorem exists_pile_gt_of_totalLength_gt :
    ∀ (piles : List (List Int)) (s : Nat),
      totalLength piles > piles.length * s →
      ∃ p, p ∈ piles ∧ p.length > s
  | [], s, h => by simp [totalLength] at h
  | p :: ps, s, h => by
    by_cases hp : p.length > s
    · exact ⟨p, List.Mem.head ps, hp⟩
    · simp only [totalLength, List.length_cons, Nat.add_mul, Nat.one_mul] at h
      have hps : totalLength ps > ps.length * s := by omega
      obtain ⟨q, hq_mem, hq_gt⟩ := exists_pile_gt_of_totalLength_gt ps s hps
      exact ⟨q, List.Mem.tail p hq_mem, hq_gt⟩

/--
Erdős–Szekeres Theorem (1935):
Every sequence of length strictly greater than `r * s` contains either a strictly increasing
subsequence of length `> r` or a non-increasing subsequence of length `> s`.
-/
theorem erdos_szekeres (xs : List Int) (r s : Nat) (h : xs.length > r * s) :
    (∃ sub, IsIncSubseq sub xs ∧ sub.length > r) ∨
    (∃ sub, IsNonIncSubseq sub xs ∧ sub.length > s) := by
  have hdec := patiencePiles_isNonIncDecomp xs
  obtain ⟨hinc, hlen⟩ := patienceLIS_exact xs
  by_cases hgt : (patiencePiles xs).length > r
  · left
    exact ⟨patienceLIS xs, hinc, by omega⟩
  · right
    have hle : (patiencePiles xs).length ≤ r := by omega
    have hmul : (patiencePiles xs).length * s ≤ r * s := Nat.mul_le_mul_right s hle
    have htot : totalLength (patiencePiles xs) = xs.length := isNonIncDecomp_totalLength hdec
    have htot_gt : totalLength (patiencePiles xs) > (patiencePiles xs).length * s := by omega
    obtain ⟨p, hp_mem, hp_gt⟩ := exists_pile_gt_of_totalLength_gt (patiencePiles xs) s htot_gt
    exact ⟨p.reverse, isNonIncDecomp_piles_nonIncSubseq hdec p hp_mem, by simpa using hp_gt⟩

end Algorithms.LongestIncreasingSubsequence

#print axioms Algorithms.LongestIncreasingSubsequence.weak_duality
#print axioms Algorithms.LongestIncreasingSubsequence.patiencePiles_isNonIncDecomp
#print axioms Algorithms.LongestIncreasingSubsequence.patienceLIS_exact
#print axioms Algorithms.LongestIncreasingSubsequence.patienceLIS_optimal
#print axioms Algorithms.LongestIncreasingSubsequence.erdos_szekeres
