/-
  Theorem 83: Tree Diameter via Two-Sweep Farthest-Node Algorithm (Handler 1973, CLRS)

  Pure Lean 4 formalization with zero external dependencies (zero imports).

  Main results:
  1. `unique_simple_walk`: In a finite tree (connected acyclic graph on `Fin n`),
     there is a unique simple path between any two vertices `u` and `v`.
  2. `dist_le_walk_length` / `dist_eq_simple_length`: Unique simple-path length
     equals the shortest-path distance `dist T u v`, satisfying metric axioms.
  3. `tree_median`: Every triple of vertices `(a, b, c)` has a median `m` lying on
     all three unique simple paths (`d(a,b) = d(a,m)+d(m,b)`, etc.).
  4. `tree_four_point`: Buneman's 4-point (0-hyperbolicity) inequality for trees:
     `d(a,b) + d(c,d) ≤ max (d(a,c) + d(b,d)) (d(a,d) + d(b,c))`.
  5. `double_sweep_diameter` & `doubleSweepDiameter_eq_diameter`:
     If `u` maximizes `dist T r u` from any starting vertex `r`, then
     `eccentricity T u = diameter T` and `∃ v, dist T u v = diameter T`, so a
     second sweep from `u` finds the exact diameter of the tree.
-/

namespace Algorithms.TreeDiameterDoubleBFS

/-! ### 1. Simple Undirected Graphs, Walks, and Trees on `Fin n` -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u
  loopless : ∀ (u : Fin n), ¬ adj u u

inductive Walk {n : Nat} (adj : Fin n → Fin n → Prop) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk adj u u
  | cons {u v w : Fin n} (h : adj u v) (p : Walk adj v w) : Walk adj u w

def Walk.length {n : Nat} {adj : Fin n → Fin n → Prop} {u v : Fin n} :
    Walk adj u v → Nat
  | .nil _ => 0
  | .cons _ p => p.length + 1

def Walk.vertices {n : Nat} {adj : Fin n → Fin n → Prop} {u v : Fin n} :
    Walk adj u v → List (Fin n)
  | .nil u => [u]
  | .cons (u := u) _ p => u :: p.vertices

def Walk.Simple {n : Nat} {adj : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk adj u v) : Prop :=
  p.vertices.Nodup

def Walk.append {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n} :
    Walk adj u v → Walk adj v w → Walk adj u w
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

def Walk.snoc {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n} :
    Walk adj u v → adj v w → Walk adj u w
  | .nil _, h => .cons h (.nil _)
  | .cons h₁ p, h₂ => .cons h₁ (p.snoc h₂)

def Walk.reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    Walk G.adj u v → Walk G.adj v u
  | .nil u => .nil u
  | .cons h p => p.reverse.snoc (G.symm h)

/-- A graph is acyclic if it contains no simple cycle of length ≥ 3
    (equivalently, no simple path of length ≥ 2 whose endpoints are adjacent). -/
def Acyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ {u v : Fin n} (p : Walk G.adj u v), p.Simple → p.length ≥ 2 → ¬ G.adj v u

/-- A finite tree on `Fin n` is a connected acyclic simple graph. -/
structure Tree (n : Nat) extends SimpleGraph n where
  connected : ∀ u v : Fin n, Nonempty (Walk adj u v)
  acyclic : Acyclic toSimpleGraph

/-! ### 2. Basic Properties of Walks -/

theorem Walk.start_mem_vertices {n : Nat} {adj : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk adj u v) : u ∈ p.vertices := by
  cases p with
  | nil _ => exact List.mem_cons_self ..
  | cons _ _ => exact List.mem_cons_self ..

theorem Walk.end_mem_vertices {n : Nat} {adj : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk adj u v) : v ∈ p.vertices := by
  induction p with
  | nil _ => exact List.mem_cons_self ..
  | cons _ p ih => exact List.mem_cons_of_mem _ ih

theorem Walk.length_append {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk adj u v) (q : Walk adj v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Walk.append, Walk.length]
  | cons _ p ih => simp [Walk.append, Walk.length, ih]; omega

theorem Walk.length_snoc {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk adj u v) (h : adj v w) :
    (p.snoc h).length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp [Walk.snoc, Walk.length, ih]

theorem Walk.length_reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G.adj u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp [Walk.reverse, Walk.length_snoc, Walk.length, ih]

theorem Walk.vertices_snoc {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk adj u v) (h : adj v w) :
    (p.snoc h).vertices = p.vertices ++ [w] := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp [Walk.snoc, Walk.vertices, ih]

theorem Walk.vertices_reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G.adj u v) :
    p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp [Walk.reverse, Walk.vertices_snoc, Walk.vertices, ih]

theorem Walk.vertices_append {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk adj u v) (q : Walk adj v w) :
    (p.append q).vertices = p.vertices.dropLast ++ q.vertices := by
  induction p with
  | nil _ => simp [Walk.append, Walk.vertices]
  | cons _ p ih =>
    cases p with
    | nil _ => simp [Walk.append, Walk.vertices]
    | cons _ _ =>
      simp only [Walk.append, Walk.vertices] at ih ⊢
      rw [ih]
      rfl

theorem Walk.mem_vertices_append {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk adj u v) (q : Walk adj v w) {x : Fin n} :
    x ∈ (p.append q).vertices ↔ x ∈ p.vertices ∨ x ∈ q.vertices := by
  induction p with
  | nil _ =>
    simp only [Walk.append, Walk.vertices, List.mem_singleton]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact q.start_mem_vertices
      · exact hx
  | cons _ p ih =>
    simp only [Walk.append, Walk.vertices, List.mem_cons]
    rw [ih]
    constructor
    · rintro (rfl | hp | hq)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hq
    · rintro ((rfl | hp) | hq)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr hq)

theorem nodup_append_singleton {α : Type} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2 (fun h => ha (List.mem_cons_of_mem _ h))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hxs | hxa
    · exact hnd.1 hxs
    · have heq : x = a := List.mem_singleton.mp hxa
      subst heq
      exact ha (List.mem_cons_self ..)

theorem nodup_reverse_of {α : Type} {l : List α} (hl : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hl
    simp only [List.reverse_cons]
    exact nodup_append_singleton (ih hnd.2) (fun h => hnd.1 (List.mem_reverse.mp h))

theorem Walk.simple_reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    {p : Walk G.adj u v} (hp : p.Simple) : p.reverse.Simple := by
  unfold Walk.Simple at hp ⊢
  rw [Walk.vertices_reverse]
  exact nodup_reverse_of hp

theorem Walk.simple_append {n : Nat} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    {p : Walk adj u v} {q : Walk adj v w}
    (hp : p.Simple) (hq : q.Simple)
    (hdisj : ∀ x, x ∈ p.vertices → x ∈ q.vertices → x = v) :
    (p.append q).Simple := by
  induction p with
  | nil _ => exact hq
  | cons h p ih =>
    rename_i u₁ v₁ v₂
    simp only [Walk.Simple, Walk.vertices] at hp
    have hnd := List.nodup_cons.mp hp
    have ih' : (p.append q).Simple := ih hnd.2 hq (fun x hxp hxq =>
      hdisj x (List.mem_cons_of_mem _ hxp) hxq)
    simp only [Walk.Simple, Walk.append, Walk.vertices]
    refine List.nodup_cons.mpr ⟨?_, ih'⟩
    intro hmem
    rcases (Walk.mem_vertices_append p q).mp hmem with hxp | hxq
    · exact hnd.1 hxp
    · have heq : u₁ = v₂ := hdisj u₁ (List.mem_cons_self ..) hxq
      subst heq
      exact hnd.1 p.end_mem_vertices

theorem Walk.simple_nil_of_eq {n : Nat} {adj : Fin n → Fin n → Prop} {u : Fin n}
    {p : Walk adj u u} (hp : p.Simple) : p = Walk.nil u := by
  cases p with
  | nil _ => rfl
  | cons h p' =>
    exfalso
    simp only [Walk.Simple, Walk.vertices] at hp
    exact (List.nodup_cons.mp hp).1 p'.end_mem_vertices

/-! ### 3. Splitting Walks and Shortening to Simple Walks -/

/-- Drop the prefix of a walk `p : u → w` up to the first occurrence of `x ∈ p.vertices`. -/
def Walk.dropUntil {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n}
    (x : Fin n) : (p : Walk adj u w) → x ∈ p.vertices → Walk adj x w
  | .nil u, hx => by
    have heq : x = u := List.mem_singleton.mp hx
    subst heq
    exact .nil x
  | .cons (u := u) _ p, hx =>
    if h : x = u then
      h ▸ .cons ‹_› p
    else
      p.dropUntil x (by
        rcases List.mem_cons.mp hx with rfl | hp
        · exact False.elim (h rfl)
        · exact hp)

theorem Walk.dropUntil_length_le {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n}
    (x : Fin n) (p : Walk adj u w) (hx : x ∈ p.vertices) :
    (p.dropUntil x hx).length ≤ p.length := by
  induction p with
  | nil u =>
    have heq : x = u := List.mem_singleton.mp hx
    subst heq
    simp [Walk.dropUntil, Walk.length]
  | cons h p ih =>
    rename_i u₁ v₁ _
    unfold Walk.dropUntil
    split
    · next heq =>
      subst heq
      exact Nat.le_refl _
    · next hne =>
      have hxp : x ∈ p.vertices := by
        rcases List.mem_cons.mp hx with rfl | hp'
        · exact False.elim (hne rfl)
        · exact hp'
      have hle := ih hxp
      simp only [Walk.length]
      omega

theorem Walk.dropUntil_simple {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n}
    (x : Fin n) (p : Walk adj u w) (hx : x ∈ p.vertices) (hp : p.Simple) :
    (p.dropUntil x hx).Simple := by
  induction p with
  | nil u =>
    have heq : x = u := List.mem_singleton.mp hx
    subst heq
    exact hp
  | cons h p ih =>
    rename_i u₁ v₁ _
    unfold Walk.dropUntil
    split
    · next heq =>
      subst heq
      exact hp
    · next hne =>
      simp only [Walk.Simple, Walk.vertices] at hp
      have hxp : x ∈ p.vertices := by
        rcases List.mem_cons.mp hx with rfl | hp'
        · exact False.elim (hne rfl)
        · exact hp'
      exact ih hxp (List.nodup_cons.mp hp).2

/-- Shorten any walk to a simple walk with length ≤ original length. -/
def Walk.shorten {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n} :
    Walk adj u w → Walk adj u w
  | .nil u => .nil u
  | .cons (u := u) h p =>
    let s := p.shorten
    if hx : u ∈ s.vertices then
      s.dropUntil u hx
    else
      .cons h s

theorem Walk.shorten_simple {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n}
    (p : Walk adj u w) : p.shorten.Simple := by
  induction p with
  | nil u =>
    simp [Walk.shorten, Walk.Simple, Walk.vertices]
  | cons h p ih =>
    rename_i u₁ v₁ _
    simp only [Walk.shorten]
    split
    · next hx => exact Walk.dropUntil_simple u₁ p.shorten hx ih
    · next hnx =>
      simp only [Walk.Simple, Walk.vertices]
      exact List.nodup_cons.mpr ⟨hnx, ih⟩

theorem Walk.shorten_length_le {n : Nat} {adj : Fin n → Fin n → Prop} {u w : Fin n}
    (p : Walk adj u w) : p.shorten.length ≤ p.length := by
  induction p with
  | nil u => exact Nat.le_refl 0
  | cons h p ih =>
    rename_i u₁ v₁ _
    simp only [Walk.shorten]
    split
    · next hx =>
      have h1 := Walk.dropUntil_length_le u₁ p.shorten hx
      simp only [Walk.length]
      omega
    · next hnx =>
      simp only [Walk.length]
      omega

/-- Split a walk `p : a → b` at any vertex `x ∈ p.vertices` into a prefix `p₁ : a → x`
    and suffix `p₂ : x → b` with `p₁.append p₂ = p`. -/
theorem Walk.split_at {n : Nat} {adj : Fin n → Fin n → Prop} {a b : Fin n}
    (p : Walk adj a b) {x : Fin n} (hx : x ∈ p.vertices) :
    ∃ (p₁ : Walk adj a x) (p₂ : Walk adj x b),
      p₁.append p₂ = p ∧
      p₁.length + p₂.length = p.length ∧
      (p.Simple → p₁.Simple ∧ p₂.Simple ∧
        ∀ z, z ∈ p₁.vertices → z ∈ p₂.vertices → z = x) := by
  induction p with
  | nil u =>
    have heq : x = u := List.mem_singleton.mp hx
    subst heq
    refine ⟨Walk.nil x, Walk.nil x, rfl, rfl, fun hp => ⟨hp, hp, fun z hz _ => List.mem_singleton.mp hz⟩⟩
  | cons h p ih =>
    rename_i u₁ v₁ _
    by_cases hxu : x = u₁
    · subst hxu
      refine ⟨Walk.nil x, Walk.cons h p, rfl, by simp [Walk.length], fun hp => ?_⟩
      refine ⟨by simp [Walk.Simple, Walk.vertices], hp, fun z hz _ => List.mem_singleton.mp hz⟩
    · have hxp : x ∈ p.vertices := by
        rcases List.mem_cons.mp hx with rfl | hp'
        · exact False.elim (hxu rfl)
        · exact hp'
      rcases ih hxp with ⟨p₁, p₂, happ, hlen, hsimp⟩
      refine ⟨Walk.cons h p₁, p₂, by simp [Walk.append, happ],
        by simp [Walk.length]; omega, fun hp => ?_⟩
      simp only [Walk.Simple, Walk.vertices] at hp
      have hnd := List.nodup_cons.mp hp
      rcases hsimp hnd.2 with ⟨hp₁, hp₂, hdisj⟩
      have hu₁_not_p₁ : u₁ ∉ p₁.vertices := fun hm =>
        hnd.1 (happ ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inl hm))
      have hu₁_not_p₂ : u₁ ∉ p₂.vertices := fun hm =>
        hnd.1 (happ ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inr hm))
      refine ⟨List.nodup_cons.mpr ⟨hu₁_not_p₁, hp₁⟩, hp₂, fun z hz₁ hz₂ => ?_⟩
      rcases List.mem_cons.mp hz₁ with rfl | hz₁'
      · exact False.elim (hu₁_not_p₂ hz₂)
      · exact hdisj z hz₁' hz₂

/-- Split a walk `p : a → b` at the FIRST vertex of `p` satisfying a decidable predicate `P`. -/
theorem Walk.split_first {n : Nat} {adj : Fin n → Fin n → Prop} {a b : Fin n}
    (P : Fin n → Prop) [DecidablePred P]
    (p : Walk adj a b) (hex : ∃ y, y ∈ p.vertices ∧ P y) :
    ∃ (w : Fin n) (p₁ : Walk adj a w) (p₂ : Walk adj w b),
      P w ∧
      p₁.append p₂ = p ∧
      (∀ z, z ∈ p₁.vertices → P z → z = w) ∧
      (p.Simple → p₁.Simple ∧ p₂.Simple) := by
  induction p with
  | nil u =>
    rcases hex with ⟨y, hy, hPy⟩
    have heq : y = u := List.mem_singleton.mp hy
    subst heq
    exact ⟨y, Walk.nil y, Walk.nil y, hPy, rfl,
      fun z hz _ => List.mem_singleton.mp hz,
      fun hp => ⟨hp, hp⟩⟩
  | cons h p ih =>
    rename_i u₁ v₁ _
    by_cases hPu : P u₁
    · exact ⟨u₁, Walk.nil u₁, Walk.cons h p, hPu, rfl,
        fun z hz _ => List.mem_singleton.mp hz,
        fun hp => ⟨by simp [Walk.Simple, Walk.vertices], hp⟩⟩
    · have hex' : ∃ y, y ∈ p.vertices ∧ P y := by
        rcases hex with ⟨y, hy, hPy⟩
        rcases List.mem_cons.mp hy with rfl | hyp
        · exact False.elim (hPu hPy)
        · exact ⟨y, hyp, hPy⟩
      rcases ih hex' with ⟨w, p₁, p₂, hPw, happ, hfirst, hsimp⟩
      refine ⟨w, Walk.cons h p₁, p₂, hPw, by simp [Walk.append, happ], ?_, ?_⟩
      · intro z hz hPz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact False.elim (hPu hPz)
        · exact hfirst z hz' hPz
      · intro hp
        simp only [Walk.Simple, Walk.vertices] at hp
        have hnd := List.nodup_cons.mp hp
        rcases hsimp hnd.2 with ⟨hp₁, hp₂⟩
        have hu₁_not_p₁ : u₁ ∉ p₁.vertices := fun hm =>
          hnd.1 (happ ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inl hm))
        exact ⟨List.nodup_cons.mpr ⟨hu₁_not_p₁, hp₁⟩, hp₂⟩

/-- Split a walk `p : a → b` at the LAST vertex of `p` satisfying a decidable predicate `P`. -/
theorem Walk.split_last {n : Nat} {adj : Fin n → Fin n → Prop} {a b : Fin n}
    (P : Fin n → Prop) [DecidablePred P]
    (p : Walk adj a b) (hex : ∃ y, y ∈ p.vertices ∧ P y) :
    ∃ (w : Fin n) (p₁ : Walk adj a w) (p₂ : Walk adj w b),
      P w ∧
      p₁.append p₂ = p ∧
      p₁.length + p₂.length = p.length ∧
      (∀ z, z ∈ p₂.vertices → P z → z = w) ∧
      (p.Simple → p₁.Simple ∧ p₂.Simple) := by
  induction p with
  | nil u =>
    rcases hex with ⟨y, hy, hPy⟩
    have heq : y = u := List.mem_singleton.mp hy
    subst heq
    exact ⟨y, Walk.nil y, Walk.nil y, hPy, rfl, rfl,
      fun z hz _ => List.mem_singleton.mp hz,
      fun hp => ⟨hp, hp⟩⟩
  | cons h p ih =>
    rename_i u₁ v₁ _
    by_cases hex' : ∃ y, y ∈ p.vertices ∧ P y
    · rcases ih hex' with ⟨w, p₁, p₂, hPw, happ, hlen, hlast, hsimp⟩
      refine ⟨w, Walk.cons h p₁, p₂, hPw, by simp [Walk.append, happ],
        by simp [Walk.length]; omega, hlast, fun hp => ?_⟩
      simp only [Walk.Simple, Walk.vertices] at hp
      have hnd := List.nodup_cons.mp hp
      rcases hsimp hnd.2 with ⟨hp₁, hp₂⟩
      have hu₁_not_p₁ : u₁ ∉ p₁.vertices := fun hm =>
        hnd.1 (happ ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inl hm))
      exact ⟨List.nodup_cons.mpr ⟨hu₁_not_p₁, hp₁⟩, hp₂⟩
    · have hPu : P u₁ := by
        rcases hex with ⟨y, hy, hPy⟩
        rcases List.mem_cons.mp hy with rfl | hyp
        · exact hPy
        · exact False.elim (hex' ⟨y, hyp, hPy⟩)
      refine ⟨u₁, Walk.nil u₁, Walk.cons h p, hPu, rfl, by simp [Walk.length], ?_, ?_⟩
      · intro z hz hPz
        rcases List.mem_cons.mp hz with rfl | hzp
        · rfl
        · exact False.elim (hex' ⟨z, hzp, hPz⟩)
      · intro hp
        exact ⟨by simp [Walk.Simple, Walk.vertices], hp⟩

/-! ### 4. Uniqueness of Simple Paths in Trees -/

/-- **Theorem 1 (Unique Simple Paths):**
    In any acyclic graph (and hence any tree), there is at most one simple walk
    between any two vertices `u` and `v`. -/
theorem unique_simple_walk {n : Nat} {G : SimpleGraph n} (hAcyc : Acyclic G)
    {u v : Fin n} (p q : Walk G.adj u v) (hp : p.Simple) (hq : q.Simple) :
    p = q := by
  induction p with
  | nil u =>
    exact (Walk.simple_nil_of_eq hq).symm
  | cons h₁ p' ih =>
    rename_i u₁ v₁ v_end
    cases q with
    | nil _ =>
      exfalso
      simp only [Walk.Simple, Walk.vertices] at hp
      exact (List.nodup_cons.mp hp).1 p'.end_mem_vertices
    | cons h₂ q' =>
      rename_i v₂
      simp only [Walk.Simple, Walk.vertices] at hp hq
      have hndp := List.nodup_cons.mp hp
      have hndq := List.nodup_cons.mp hq
      by_cases hv : v₁ = v₂
      · subst hv
        have heq := ih q' hndp.2 hndq.2
        subst heq
        rfl
      · -- Diverging first steps `u₁ → v₁` and `u₁ → v₂` must reconverge at some `w`
        -- forming a simple cycle, contradicting `hAcyc`.
        exfalso
        have hex : ∃ y, y ∈ p'.vertices ∧ y ∈ q'.vertices :=
          ⟨v_end, p'.end_mem_vertices, q'.end_mem_vertices⟩
        rcases Walk.split_first (fun y => y ∈ q'.vertices) p' hex with
          ⟨w, p₁, p₂, hw_q', happ_p, hfirst, hsimp_p⟩
        rcases hsimp_p hndp.2 with ⟨hp₁, _⟩
        rcases Walk.split_at q' hw_q' with ⟨q₁, q₂, happ_q, _, hsimp_q⟩
        rcases hsimp_q hndq.2 with ⟨hq₁, _, _⟩
        have hdisj : ∀ z, z ∈ p₁.vertices → z ∈ q₁.reverse.vertices → z = w := by
          intro z hzp hzq
          rw [Walk.vertices_reverse, List.mem_reverse] at hzq
          have hzq' : z ∈ q'.vertices :=
            happ_q ▸ (Walk.mem_vertices_append q₁ q₂).mpr (Or.inl hzq)
          exact hfirst z hzp hzq'
        let hloop_body : Walk G.adj v₁ v₂ := p₁.append q₁.reverse
        have hloop_body_simp : hloop_body.Simple :=
          Walk.simple_append hp₁ (Walk.simple_reverse hq₁) hdisj
        have hu₁_not_body : u₁ ∉ hloop_body.vertices := by
          intro hm
          rcases (Walk.mem_vertices_append p₁ q₁.reverse).mp hm with hmp | hmq
          · exact hndp.1 (happ_p ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inl hmp))
          · rw [Walk.vertices_reverse, List.mem_reverse] at hmq
            exact hndq.1 (happ_q ▸ (Walk.mem_vertices_append q₁ q₂).mpr (Or.inl hmq))
        let cyc : Walk G.adj u₁ v₂ := Walk.cons h₁ hloop_body
        have hcyc_simp : cyc.Simple := List.nodup_cons.mpr ⟨hu₁_not_body, hloop_body_simp⟩
        have hbody_pos : hloop_body.length ≥ 1 := by
          cases hloop_body with
          | nil _ => exact False.elim (hv rfl)
          | cons _ _ => simp [Walk.length]
        have hcyc_len : cyc.length ≥ 2 := by
          simp only [cyc, Walk.length]
          omega
        exact hAcyc cyc hcyc_simp hcyc_len (G.symm h₂)

/-! ### 5. Unique Simple Path and Tree Distance -/

/-- The unique simple path between `u` and `v` in tree `T`. -/
noncomputable def Tree.path {n : Nat} (T : Tree n) (u v : Fin n) : Walk T.adj u v :=
  (Classical.choice (T.connected u v)).shorten

theorem Tree.path_simple {n : Nat} (T : Tree n) (u v : Fin n) :
    (T.path u v).Simple :=
  Walk.shorten_simple _

theorem Tree.path_eq_of_simple {n : Nat} (T : Tree n) {u v : Fin n}
    (p : Walk T.adj u v) (hp : p.Simple) :
    p = T.path u v :=
  unique_simple_walk T.acyclic p (T.path u v) hp (T.path_simple u v)

/-- The tree distance `dist T u v` is the length of the unique simple path from `u` to `v`. -/
noncomputable def dist {n : Nat} (T : Tree n) (u v : Fin n) : Nat :=
  (T.path u v).length

theorem dist_eq_simple_length {n : Nat} (T : Tree n) {u v : Fin n}
    (p : Walk T.adj u v) (hp : p.Simple) :
    dist T u v = p.length := by
  unfold dist
  rw [T.path_eq_of_simple p hp]

theorem dist_le_walk_length {n : Nat} (T : Tree n) {u v : Fin n}
    (p : Walk T.adj u v) :
    dist T u v ≤ p.length := by
  rw [dist_eq_simple_length T p.shorten p.shorten_simple]
  exact p.shorten_length_le

theorem dist_self {n : Nat} (T : Tree n) (u : Fin n) : dist T u u = 0 := by
  rw [dist_eq_simple_length T (Walk.nil u) (by simp [Walk.Simple, Walk.vertices])]
  rfl

theorem dist_symm {n : Nat} (T : Tree n) (u v : Fin n) : dist T u v = dist T v u := by
  have hrev := Walk.simple_reverse (T.path_simple u v)
  rw [dist_eq_simple_length T (T.path u v).reverse hrev, Walk.length_reverse]
  rfl

theorem dist_triangle {n : Nat} (T : Tree n) (u v w : Fin n) :
    dist T u w ≤ dist T u v + dist T v w := by
  have hle := dist_le_walk_length T ((T.path u v).append (T.path v w))
  rw [Walk.length_append] at hle
  exact hle

/-! ### 6. Tree Median and Buneman's Four-Point Condition -/

/-- If `x` lies on the unique simple path from `a` to `b`, then `d(a, b) = d(a, x) + d(x, b)`. -/
theorem dist_split_of_mem {n : Nat} (T : Tree n) {a b x : Fin n}
    (hx : x ∈ (T.path a b).vertices) :
    dist T a b = dist T a x + dist T x b := by
  rcases Walk.split_at (T.path a b) hx with ⟨p₁, p₂, _, hlen, hsimp⟩
  rcases hsimp (T.path_simple a b) with ⟨hp₁, hp₂, _⟩
  rw [dist_eq_simple_length T p₁ hp₁, dist_eq_simple_length T p₂ hp₂]
  exact hlen.symm

/-- Two vertices `m₁, m₂` on the unique simple path from `a` to `b` are linearly ordered. -/
theorem dist_two_on_path {n : Nat} (T : Tree n) {a b m₁ m₂ : Fin n}
    (hm₁ : m₁ ∈ (T.path a b).vertices) (hm₂ : m₂ ∈ (T.path a b).vertices) :
    (dist T a b = dist T a m₁ + dist T m₁ m₂ + dist T m₂ b ∧
      dist T a m₂ = dist T a m₁ + dist T m₁ m₂ ∧
      dist T m₁ b = dist T m₁ m₂ + dist T m₂ b) ∨
    (dist T a b = dist T a m₂ + dist T m₂ m₁ + dist T m₁ b ∧
      dist T a m₁ = dist T a m₂ + dist T m₂ m₁ ∧
      dist T m₂ b = dist T m₂ m₁ + dist T m₁ b) := by
  rcases Walk.split_at (T.path a b) hm₁ with ⟨p₁, p₂, happ, hlen, hsimp⟩
  rcases hsimp (T.path_simple a b) with ⟨hp₁, hp₂, _⟩
  have hm₂_mem : m₂ ∈ p₁.vertices ∨ m₂ ∈ p₂.vertices :=
    (Walk.mem_vertices_append p₁ p₂).mp (happ.symm ▸ hm₂)
  rcases hm₂_mem with hleft | hright
  · -- `m₂` lies on `p₁ : a → m₁`
    right
    have hp₁_eq : p₁ = T.path a m₁ := T.path_eq_of_simple p₁ hp₁
    have hp₂_eq : p₂ = T.path m₁ b := T.path_eq_of_simple p₂ hp₂
    have h1 : dist T a m₁ = dist T a m₂ + dist T m₂ m₁ :=
      dist_split_of_mem T (hp₁_eq ▸ hleft)
    have h2 : dist T a b = dist T a m₁ + dist T m₁ b :=
      dist_split_of_mem T hm₁
    -- Also `m₁` lies on `T.path m₂ b` because splitting `p₁` at `m₂` gives `q₂ : m₂ → m₁`,
    -- and `q₂.append p₂` is simple!
    rcases Walk.split_at p₁ hleft with ⟨q₁, q₂, happ_q, hlen_q, hsimp_q⟩
    rcases hsimp_q hp₁ with ⟨_, hq₂, _⟩
    have h3 : dist T m₂ b = dist T m₂ m₁ + dist T m₁ b := by
      -- Since `q₁.append (q₂.append p₂)` has the same vertices as `p₁.append p₂ = T.path a b`,
      -- `q₂.append p₂` is simple.
      have hdisj : ∀ z, z ∈ q₂.vertices → z ∈ p₂.vertices → z = m₁ := by
        intro z hz₁ hz₂
        rcases hsimp (T.path_simple a b) with ⟨_, _, hdisj_p⟩
        exact hdisj_p z (happ_q ▸ (Walk.mem_vertices_append q₁ q₂).mpr (Or.inr hz₁)) hz₂
      have hq₂p₂_simp : (q₂.append p₂).Simple := Walk.simple_append hq₂ hp₂ hdisj
      rw [dist_eq_simple_length T (q₂.append p₂) hq₂p₂_simp, Walk.length_append,
        dist_eq_simple_length T q₂ hq₂, dist_eq_simple_length T p₂ hp₂]
    exact ⟨by omega, h1, h3⟩
  · -- `m₂` lies on `p₂ : m₁ → b`
    left
    have hp₂_eq : p₂ = T.path m₁ b := T.path_eq_of_simple p₂ hp₂
    have h1 : dist T m₁ b = dist T m₁ m₂ + dist T m₂ b :=
      dist_split_of_mem T (hp₂_eq ▸ hright)
    have h2 : dist T a b = dist T a m₁ + dist T m₁ b :=
      dist_split_of_mem T hm₁
    rcases Walk.split_at p₂ hright with ⟨q₁, q₂, happ_q, _, hsimp_q⟩
    rcases hsimp_q hp₂ with ⟨hq₁, _, _⟩
    have h3 : dist T a m₂ = dist T a m₁ + dist T m₁ m₂ := by
      have hdisj : ∀ z, z ∈ p₁.vertices → z ∈ q₁.vertices → z = m₁ := by
        intro z hz₁ hz₂
        rcases hsimp (T.path_simple a b) with ⟨_, _, hdisj_p⟩
        exact hdisj_p z hz₁ (happ_q ▸ (Walk.mem_vertices_append q₁ q₂).mpr (Or.inl hz₂))
      have hp₁q₁_simp : (p₁.append q₁).Simple := Walk.simple_append hp₁ hq₁ hdisj
      rw [dist_eq_simple_length T (p₁.append q₁) hp₁q₁_simp, Walk.length_append,
        dist_eq_simple_length T p₁ hp₁, dist_eq_simple_length T q₁ hq₁]
    exact ⟨by omega, h3, h1⟩

/-- **Theorem 2 (Tree Median):**
    For any three vertices `a, b, c` in a tree `T`, there exists a median vertex `m`
    lying on the unique simple path from `a` to `b` such that:
    - `dist T a b = dist T a m + dist T m b`
    - `dist T a c = dist T a m + dist T m c`
    - `dist T b c = dist T b m + dist T m c`. -/
theorem tree_median {n : Nat} (T : Tree n) (a b c : Fin n) :
    ∃ m : Fin n,
      m ∈ (T.path a b).vertices ∧
      dist T a b = dist T a m + dist T m b ∧
      dist T a c = dist T a m + dist T m c ∧
      dist T b c = dist T b m + dist T m c := by
  have hex : ∃ y, y ∈ (T.path a b).vertices ∧ y ∈ (T.path a c).vertices :=
    ⟨a, (T.path a b).start_mem_vertices, (T.path a c).start_mem_vertices⟩
  rcases Walk.split_last (fun y => y ∈ (T.path a c).vertices) (T.path a b) hex with
    ⟨m, p₁, p₂, hm_ac, happ_ab, hlen_ab, hlast, hsimp_ab⟩
  rcases hsimp_ab (T.path_simple a b) with ⟨hp₁, hp₂⟩
  rcases Walk.split_at (T.path a c) hm_ac with ⟨q₁', q₂', happ_ac', hlen_ac', hsimp_ac'⟩
  rcases hsimp_ac' (T.path_simple a c) with ⟨hq₁', hq₂', _⟩
  have hm_ab : m ∈ (T.path a b).vertices :=
    happ_ab ▸ (Walk.mem_vertices_append p₁ p₂).mpr (Or.inr p₂.start_mem_vertices)
  have hdisj' : ∀ z, z ∈ p₂.reverse.vertices → z ∈ q₂'.vertices → z = m := by
    intro z hzp hzq
    rw [Walk.vertices_reverse, List.mem_reverse] at hzp
    have hzq_ac : z ∈ (T.path a c).vertices :=
      happ_ac' ▸ (Walk.mem_vertices_append q₁' q₂').mpr (Or.inr hzq)
    exact hlast z hzp hzq_ac
  have hbc_simp : (p₂.reverse.append q₂').Simple :=
    Walk.simple_append (Walk.simple_reverse hp₂) hq₂' hdisj'
  refine ⟨m, hm_ab, ?_, ?_, ?_⟩
  · rw [dist_eq_simple_length T p₁ hp₁, dist_eq_simple_length T p₂ hp₂]
    exact hlen_ab.symm
  · rw [dist_eq_simple_length T q₁' hq₁', dist_eq_simple_length T q₂' hq₂']
    exact hlen_ac'.symm
  · rw [dist_eq_simple_length T (p₂.reverse.append q₂') hbc_simp, Walk.length_append,
      dist_eq_simple_length T p₂.reverse (Walk.simple_reverse hp₂),
      dist_eq_simple_length T q₂' hq₂']

/-- **Theorem 3 (Buneman's Four-Point Condition / 0-Hyperbolicity):**
    For any four vertices `a, b, c, d` in a tree `T`,
    `dist T a b + dist T c d ≤ max (dist T a c + dist T b d) (dist T a d + dist T b c)`. -/
theorem tree_four_point {n : Nat} (T : Tree n) (a b c d : Fin n) :
    dist T a b + dist T c d ≤
      max (dist T a c + dist T b d) (dist T a d + dist T b c) := by
  rcases tree_median T a b c with ⟨m₁, hm₁_ab, _, hac, hbc⟩
  rcases tree_median T a b d with ⟨m₂, hm₂_ab, _, had, hbd⟩
  rcases dist_two_on_path T hm₁_ab hm₂_ab with
    ⟨hab, ham₂, hm₁b⟩ | ⟨hab, ham₁, hm₂b⟩
  · -- `m₁` precedes `m₂` on `path a b`
    have hcd : dist T c d ≤ dist T c m₁ + dist T m₁ m₂ + dist T m₂ d := by
      have h1 := dist_triangle T c m₁ d
      have h2 := dist_triangle T m₁ m₂ d
      omega
    have hcm₁ : dist T c m₁ = dist T m₁ c := dist_symm T c m₁
    have hbm₁ : dist T b m₁ = dist T m₁ b := dist_symm T b m₁
    have hle : dist T a b + dist T c d ≤ dist T a d + dist T b c := by omega
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  · -- `m₂` precedes `m₁` on `path a b`
    have hcd : dist T c d ≤ dist T c m₂ + dist T m₂ m₁ + dist T m₁ d := by
      have h1 := dist_triangle T c m₂ d
      have h2 := dist_triangle T m₂ m₁ d
      omega
    have hcm₁ : dist T c m₁ = dist T m₁ c := dist_symm T c m₁
    have hcm₂ : dist T c m₂ = dist T m₂ c := dist_symm T c m₂
    have hdm₂ : dist T d m₂ = dist T m₂ d := dist_symm T d m₂
    have hbm₂ : dist T b m₂ = dist T m₂ b := dist_symm T b m₂
    have hdm₁ : dist T d m₁ = dist T m₁ d := dist_symm T d m₁
    have hcd' : dist T c d ≤ dist T m₁ c + dist T m₂ m₁ + dist T m₂ d := by
      have h1 := dist_triangle T c m₁ d
      have h2 := dist_triangle T m₁ m₂ d
      have hm12 : dist T m₁ m₂ = dist T m₂ m₁ := dist_symm T m₁ m₂
      omega
    have hle : dist T a b + dist T c d ≤ dist T a c + dist T b d := by omega
    exact Nat.le_trans hle (Nat.le_max_left _ _)

/-! ### 7. Eccentricity, Diameter, and Two-Sweep Algorithm -/

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {x : Nat} {L : List Nat} (hx : x ∈ L) : x ≤ listMax L := by
  induction L with
  | nil => cases hx
  | cons a xs ih =>
    simp only [listMax]
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

theorem listMax_le {m : Nat} {L : List Nat} (h : ∀ x ∈ L, x ≤ m) : listMax L ≤ m := by
  induction L with
  | nil => exact Nat.zero_le m
  | cons a xs ih =>
    simp only [listMax]
    exact Nat.max_le.mpr ⟨h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem exists_eq_listMax {L : List Nat} (hne : L ≠ []) : ∃ x ∈ L, x = listMax L := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    cases xs with
    | nil =>
      exact ⟨a, List.mem_cons_self .., by simp [listMax]⟩
    | cons b ys =>
      rcases ih (by intro h; cases h) with ⟨x, hx, hxeq⟩
      by_cases hle : a ≤ listMax (b :: ys)
      · exact ⟨x, List.mem_cons_of_mem _ hx, by
          change x = max a (listMax (b :: ys))
          rw [hxeq, Nat.max_eq_right hle]⟩
      · exact ⟨a, List.mem_cons_self .., by
          change a = max a (listMax (b :: ys))
          rw [Nat.max_eq_left (by omega)]⟩

/-- Eccentricity of vertex `u`: `ecc(u) = max_{v ∈ V} dist(u, v)`. -/
noncomputable def eccentricity {n : Nat} (T : Tree n) (u : Fin n) : Nat :=
  listMax ((List.finRange n).map (dist T u))

/-- Diameter of tree `T`: `diam(T) = max_{u ∈ V} ecc(u) = max_{u, v ∈ V} dist(u, v)`. -/
noncomputable def diameter {n : Nat} (T : Tree n) : Nat :=
  listMax ((List.finRange n).map (eccentricity T))

theorem dist_le_eccentricity {n : Nat} (T : Tree n) (u v : Fin n) :
    dist T u v ≤ eccentricity T u :=
  le_listMax (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

theorem eccentricity_le {n : Nat} (T : Tree n) (u : Fin n) {m : Nat}
    (h : ∀ v : Fin n, dist T u v ≤ m) :
    eccentricity T u ≤ m := by
  apply listMax_le
  intro x hx
  rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
  exact h v

theorem eccentricity_achieved {n : Nat} (T : Tree n) (u : Fin n) :
    ∃ v : Fin n, dist T u v = eccentricity T u := by
  have hne : ((List.finRange n).map (dist T u)) ≠ [] := by
    intro h
    have hmem : dist T u u ∈ ((List.finRange n).map (dist T u)) :=
      List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
    rw [h] at hmem
    cases hmem
  rcases exists_eq_listMax hne with ⟨d, hd, hdeq⟩
  rcases List.mem_map.mp hd with ⟨v, _, rfl⟩
  exact ⟨v, hdeq⟩

theorem eccentricity_le_diameter {n : Nat} (T : Tree n) (u : Fin n) :
    eccentricity T u ≤ diameter T :=
  le_listMax (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

theorem dist_le_diameter {n : Nat} (T : Tree n) (u v : Fin n) :
    dist T u v ≤ diameter T :=
  Nat.le_trans (dist_le_eccentricity T u v) (eccentricity_le_diameter T u)

theorem diameter_achieved {n : Nat} (T : Tree n) (hn : 0 < n) :
    ∃ x y : Fin n, dist T x y = diameter T := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hne : ((List.finRange n).map (eccentricity T)) ≠ [] := by
    intro h
    have hmem : eccentricity T v₀ ∈ ((List.finRange n).map (eccentricity T)) :=
      List.mem_map.mpr ⟨v₀, List.mem_finRange v₀, rfl⟩
    rw [h] at hmem
    cases hmem
  rcases exists_eq_listMax hne with ⟨e, he, heeq⟩
  rcases List.mem_map.mp he with ⟨x, _, rfl⟩
  rcases eccentricity_achieved T x with ⟨y, hxy⟩
  exact ⟨x, y, hxy.trans heeq⟩

/-! ### 8. Main Theorem: Double-Sweep Diameter Algorithm Correctness -/

/-- **Theorem 4 (Double-Sweep Diameter Theorem — Handler 1973, CLRS):**
    Let `T` be a finite tree on `Fin n` and `r : Fin n` any starting vertex.
    If `u : Fin n` maximizes `dist T r u` (a farthest vertex found by BFS/DFS from `r`),
    then `u` is an endpoint of a diametral path:
    `∃ v, dist T u v = diameter T` and `eccentricity T u = diameter T`. -/
theorem double_sweep_diameter {n : Nat} (T : Tree n) (r u : Fin n)
    (hmax : ∀ w : Fin n, dist T r w ≤ dist T r u) :
    eccentricity T u = diameter T ∧ ∃ v : Fin n, dist T u v = diameter T := by
  rcases diameter_achieved T (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) with ⟨x, y, hxy⟩
  have h4 := tree_four_point T r u x y
  have hrx : dist T r x ≤ dist T r u := hmax x
  have hry : dist T r y ≤ dist T r u := hmax y
  have hge : diameter T ≤ dist T u x ∨ diameter T ≤ dist T u y := by
    by_cases hcmp : dist T r x + dist T u y ≤ dist T r y + dist T u x
    · rw [Nat.max_eq_right hcmp] at h4
      left; omega
    · rw [Nat.max_eq_left (by omega)] at h4
      right; omega
  have hex : ∃ v : Fin n, dist T u v = diameter T := by
    rcases hge with hx_ge | hy_ge
    · exact ⟨x, Nat.le_antisymm (dist_le_diameter T u x) hx_ge⟩
    · exact ⟨y, Nat.le_antisymm (dist_le_diameter T u y) hy_ge⟩
  rcases hex with ⟨v, hv⟩
  have hecc : eccentricity T u = diameter T := by
    apply Nat.le_antisymm (eccentricity_le_diameter T u)
    rw [← hv]
    exact dist_le_eccentricity T u v
  exact ⟨hecc, v, hv⟩

/-- Pick a farthest vertex from `r` in a single sweep over `Fin n`. -/
noncomputable def farthestFromAux {n : Nat} (T : Tree n) (r : Fin n)
    (best : Fin n) : List (Fin n) → Fin n
  | [] => best
  | v :: vs =>
    if dist T r best < dist T r v then
      farthestFromAux T r v vs
    else
      farthestFromAux T r best vs

theorem farthestFromAux_ge_best {n : Nat} (T : Tree n) (r best : Fin n) (L : List (Fin n)) :
    dist T r best ≤ dist T r (farthestFromAux T r best L) := by
  induction L generalizing best with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [farthestFromAux]
    split
    · next hlt =>
      have := ih v
      omega
    · next _ =>
      exact ih best

theorem farthestFromAux_ge_mem {n : Nat} (T : Tree n) (r best : Fin n) (L : List (Fin n))
    {w : Fin n} (hw : w ∈ L) :
    dist T r w ≤ dist T r (farthestFromAux T r best L) := by
  induction L generalizing best with
  | nil => cases hw
  | cons v vs ih =>
    simp only [farthestFromAux]
    rcases List.mem_cons.mp hw with rfl | hws
    · split
      · exact farthestFromAux_ge_best T r w vs
      · next hnot =>
        have := farthestFromAux_ge_best T r best vs
        omega
    · split
      · exact ih v hws
      · exact ih best hws

/-- Single sweep: returns a vertex maximizing `dist T r ·`. -/
noncomputable def farthestNode {n : Nat} (T : Tree n) (r : Fin n) : Fin n :=
  farthestFromAux T r r (List.finRange n)

theorem farthestNode_maximizes {n : Nat} (T : Tree n) (r w : Fin n) :
    dist T r w ≤ dist T r (farthestNode T r) :=
  farthestFromAux_ge_mem T r r (List.finRange n) (List.mem_finRange w)

/-- Two-sweep diameter algorithm: sweep from `r` to find `u`, then sweep from `u` to find `v`,
    and return `dist T u v`. -/
noncomputable def doubleSweepDiameter {n : Nat} (T : Tree n) (r : Fin n) : Nat :=
  let u := farthestNode T r
  let v := farthestNode T u
  dist T u v

/-- **Corollary (End-to-End Two-Sweep Algorithm Correctness):**
    For any finite tree `T` and any starting vertex `r`, `doubleSweepDiameter T r = diameter T`. -/
theorem doubleSweepDiameter_eq_diameter {n : Nat} (T : Tree n) (r : Fin n) :
    doubleSweepDiameter T r = diameter T := by
  unfold doubleSweepDiameter
  dsimp only
  have h1 := double_sweep_diameter T r (farthestNode T r) (farthestNode_maximizes T r)
  have hmax2 := farthestNode_maximizes T (farthestNode T r)
  rcases h1.2 with ⟨v', hv'⟩
  have hge : diameter T ≤ dist T (farthestNode T r) (farthestNode T (farthestNode T r)) := by
    rw [← hv']
    exact hmax2 v'
  exact Nat.le_antisymm (dist_le_diameter T _ _) hge

end Algorithms.TreeDiameterDoubleBFS

#print axioms Algorithms.TreeDiameterDoubleBFS.unique_simple_walk
#print axioms Algorithms.TreeDiameterDoubleBFS.tree_median
#print axioms Algorithms.TreeDiameterDoubleBFS.tree_four_point
#print axioms Algorithms.TreeDiameterDoubleBFS.double_sweep_diameter
#print axioms Algorithms.TreeDiameterDoubleBFS.doubleSweepDiameter_eq_diameter
