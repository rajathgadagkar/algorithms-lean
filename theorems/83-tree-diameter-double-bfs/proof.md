# Theorem 83: Tree Diameter via Two-Sweep Farthest-Node Algorithm

## Historical Context

Computing the **diameter** of a tree — the maximum shortest-path distance $\mathrm{diam}(T) = \max_{u, v \in V} d(u, v)$ — is a classic linear-time graph algorithm. **Gabriel Y. Handler** (1973, *"Minimax Location of a Facility in an Undirected Tree Graph"*, *Transportation Science* 7(3):287–293) proved that in any tree, starting from an arbitrary root $r$, finding a farthest vertex $u \in \arg\max_w d(r, w)$ via one breadth-first or depth-first sweep, and then finding a farthest vertex $v \in \arg\max_w d(u, w)$ via a second sweep from $u$ always yields an exact diametral pair with $d(u, v) = \mathrm{diam}(T)$ in $O(V)$ time (featured as a classic problem in CLRS). The geometric engine behind this result is **Buneman's 4-point condition** (0-hyperbolicity of tree metrics, Buneman 1974), which gives an elegant, purely metric proof of the two-sweep theorem.

---

## Theorem Statement

Let $T : \mathrm{Tree}\ n$ be a finite connected acyclic simple undirected graph on $\mathrm{Fin}\ n$, with unique simple-path distance $\mathrm{dist}\ T\ u\ v$, vertex eccentricity $\mathrm{eccentricity}\ T\ u := \max_{v \in \mathrm{Fin}\ n} \mathrm{dist}\ T\ u\ v$, and tree diameter $\mathrm{diameter}\ T := \max_{u \in \mathrm{Fin}\ n} \mathrm{eccentricity}\ T\ u$.

1. **Unique Simple Paths (`unique_simple_walk`):**
   Between any two vertices $u, v \in \mathrm{Fin}\ n$, there exists a unique simple walk `T.path u v`, and its length `dist T u v` equals the shortest-path distance (`dist_le_walk_length`, `dist_eq_simple_length`).
2. **Tree Median (`tree_median`):**
   For any three vertices $a, b, c \in \mathrm{Fin}\ n$, there exists a median vertex $m$ on the unique simple path from $a$ to $b$ such that
   $$d(a, b) = d(a, m) + d(m, b), \quad d(a, c) = d(a, m) + d(m, c), \quad d(b, c) = d(b, m) + d(m, c).$$
3. **Buneman's 4-Point Condition (`tree_four_point`):**
   For any four vertices $a, b, c, d \in \mathrm{Fin}\ n$,
   $$d(a, b) + d(c, d) \le \max\big(d(a, c) + d(b, d),\ d(a, d) + d(b, c)\big).$$
4. **Double-Sweep Diameter Theorem (`double_sweep_diameter`, `doubleSweepDiameter_eq_diameter`):**
   For any starting vertex $r \in \mathrm{Fin}\ n$, if $u$ maximizes $d(r, \cdot)$ (i.e., $\forall w,\ d(r, w) \le d(r, u)$), then
   $$\mathrm{eccentricity}\ T\ u = \mathrm{diameter}\ T \quad \text{and} \quad \exists v \in \mathrm{Fin}\ n,\ d(u, v) = \mathrm{diameter}\ T.$$
   Consequently, running two sweeps (`doubleSweepDiameter T r`) returns the exact tree diameter `diameter T`.

---

## Proof Overview

- **Walk Shortening & Unique Simple Paths (`Walk.shorten`, `unique_simple_walk`):** Any walk is shortened to a simple walk of no greater length by dropping cycles via `Walk.dropUntil`. If two simple walks $p, q$ from $u$ to $v$ diverge at their first step, splitting $p'$ at its first intersection $w$ with $q'$ (`Walk.split_first`) and appending the reversed prefix of $q'$ produces a simple walk of length $\ge 2$ whose endpoints are adjacent, contradicting `Acyclic`.
- **Tree Median (`tree_median`):** Splitting `T.path a b` at its **last** vertex $m$ belonging to `T.path a c` (`Walk.split_last`) yields suffixes $p_2 : m \to b$ and $q_2' : m \to c$ intersecting solely at $m$. Thus `p₂.reverse.append q₂'` is a simple walk from $b$ to $c$, so by uniqueness its length equals $d(b, c) = d(b, m) + d(m, c)$.
- **Four-Point Condition (`tree_four_point`):** Let $m_1$ be the median of $(a, b, c)$ and $m_2$ be the median of $(a, b, d)$. Both lie on `T.path a b`, so one precedes the other (`dist_two_on_path`). If $m_1$ precedes $m_2$, the triangle inequality $d(c, d) \le d(c, m_1) + d(m_1, m_2) + d(m_2, d)$ combines with the path decompositions to give $d(a, b) + d(c, d) \le d(a, d) + d(b, c)$; symmetrically, if $m_2$ precedes $m_1$, then $d(a, b) + d(c, d) \le d(a, c) + d(b, d)$.
- **Double-Sweep Correctness (`double_sweep_diameter`):** Let $(x, y)$ be a diametral pair with $d(x, y) = \mathrm{diameter}\ T$ (`diameter_achieved`). Applying `tree_four_point T r u x y` gives
  $$d(r, u) + d(x, y) \le \max\big(d(r, x) + d(u, y),\ d(r, y) + d(u, x)\big).$$
  Because $d(r, x) \le d(r, u)$ and $d(r, y) \le d(r, u)$, whichever branch achieves the maximum yields $d(x, y) \le d(u, y)$ or $d(x, y) \le d(u, x)$. Together with $d(u, \cdot) \le \mathrm{diameter}\ T$, this proves $u$ is an endpoint of a diametral path and `eccentricity T u = diameter T`.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Simple undirected graphs, walks, acyclicity, finite trees | `Algorithms.TreeDiameterDoubleBFS.SimpleGraph`, `Walk`, `Acyclic`, `Tree` |
| Walk shortening to simple walks | `Algorithms.TreeDiameterDoubleBFS.Walk.shorten`, `Walk.shorten_simple`, `Walk.shorten_length_le` |
| Uniqueness of simple paths in trees | `Algorithms.TreeDiameterDoubleBFS.unique_simple_walk` |
| Unique simple-path distance & metric axioms | `Algorithms.TreeDiameterDoubleBFS.dist`, `dist_eq_simple_length`, `dist_le_walk_length`, `dist_symm`, `dist_triangle` |
| Tree median existence | `Algorithms.TreeDiameterDoubleBFS.tree_median` |
| Buneman's 4-point condition (0-hyperbolicity) | `Algorithms.TreeDiameterDoubleBFS.tree_four_point` |
| Eccentricity and diameter definitions | `Algorithms.TreeDiameterDoubleBFS.eccentricity`, `diameter` |
| Double-sweep diameter theorem & algorithm correctness | `Algorithms.TreeDiameterDoubleBFS.double_sweep_diameter`, `doubleSweepDiameter`, `doubleSweepDiameter_eq_diameter` |
