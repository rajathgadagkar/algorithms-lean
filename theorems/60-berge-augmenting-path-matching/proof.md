# Theorem 60: Berge's Augmenting Path Theorem for Maximum Matching

## Historical Context

A **matching** $M$ in an undirected graph $G = (V, E)$ is a set of pairwise vertex-disjoint edges, and the **maximum-cardinality matching** problem seeks a matching of largest possible size $|M|$. **Claude Berge** (1957, *"Two theorems in graph theory"*, *Proc. Natl. Acad. Sci. USA* 43(9):842–844) proved the foundational characterization of maximum matchings in **arbitrary** (not necessarily bipartite) graphs: a matching $M$ has maximum cardinality if and only if $G$ contains no **$M$-augmenting path** (an odd-length simple alternating path whose endpoints are both $M$-exposed). Berge's theorem underpins both the Hopcroft–Karp bipartite matching algorithm (1973) and Edmonds' blossom algorithm for general graphs (1965).

---

## Theorem Statement

Let $G = (\mathrm{Fin}\ n, \mathrm{adj})$ be a finite undirected simple graph (`SimpleGraph n`). A **matching** `M : Matching G` is a loopless partial involution `mate : Fin n → Option (Fin n)` with `M.mate u = some v → G.adj u v`, whose cardinality `M.size` counts undirected edges (`2 * M.size = M.matchedCount`). An **$M$-augmenting path** (`IsAugmentingPath G M P`) is a non-empty list of pairs $P = [(a_0, b_0), \dots, (a_k, b_k)]$ with $2k + 2$ pairwise distinct vertices such that $a_0$ and $b_k$ are $M$-exposed, each $(a_i, b_i)$ is an edge of $G$, and each $(b_i, a_{i+1})$ is a matching edge of $M$.

1. **Augmentation (`augment`, `augment_size`):**
   Flipping $M$ along an $M$-augmenting path $P$ (the symmetric difference $M \oplus P$) produces a valid matching `augment M P hP` of cardinality
   $$|\mathrm{augment}\ M\ P| = |M| + 1.$$
2. **Symmetric-Difference Existence (`exists_augmenting_path_of_lt`):**
   If $M$ and $M'$ are matchings of $G$ with $|M| < |M'|$, then $M \oplus M'$ contains an $M$-augmenting path in $G$.
3. **Berge's Theorem (`berge_theorem`):**
   A matching $M$ is a maximum-cardinality matching (`IsMaximumMatching M`) if and only if $G$ contains no $M$-augmenting path.

---

## Proof Overview

- **Handshaking Identity (`Matching.matchedCount_eq_two_mul_size`):** Every matched vertex $u$ satisfies either $u < \mathrm{mate}(u)$ or $u > \mathrm{mate}(u)$ (by looplessness), and $\mathrm{mate}$ bijects the two halves, proving $\mathrm{matchedCount}(M) = 2 \cdot |M|$.
- **Augmentation Correctness (`augment_size`):** Because $a_0$ and $b_k$ are $M$-exposed and every interior vertex of $P$ is $M$-matched to its neighbor inside $P$ (`augPath_mate_closed`), flipping $M$ along $P$ leaves all edges outside $P$ intact and matches the two distinct previously exposed endpoints $a_0 \neq b_k$, increasing `matchedCount` by $2$ and `size` by $1$.
- **Symmetric-Difference Involution & Pigeonhole (`exists_augmenting_path_of_lt`):** Define the partial two-step transition $\mathrm{step2}(u) = M(M'(u))$ and its exact partial inverse $\mathrm{invStep2}(w) = M'(M(w))$. Starting from any vertex $u \in A := \{x \mid M\text{-exposed} \land M'\text{-matched}\}$, we have $\mathrm{invStep2}(u) = \mathrm{none}$, so all iterates of $\mathrm{step2}$ from $u$ are pairwise distinct (`iterOpt_step2_inj`) and must terminate in $\le n$ steps (`exists_terminal_step2`).
  - If any $u \in A$ terminates at a vertex $w$ with $M'(w) = \mathrm{some}\ v$ and $M(v) = \mathrm{none}$, then the traced alternating path is simple (`even_ne_odd_along_aug`, `buildAugPairs_nodup`) and forms an $M$-augmenting path.
  - Otherwise, every $u \in A$ terminates at a vertex $f(u) \in B := \{x \mid M\text{-matched} \land M'\text{-exposed}\}$. Tracing backward via `invStep2` uniquely recovers $u$ from $f(u)$, so $f : A \to B$ is injective, yielding $|A| \le |B|$ and hence $\mathrm{matchedCount}(M') \le \mathrm{matchedCount}(M)$, contradicting $|M| < |M'|$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Matching & cardinality handshaking identity | `Algorithms.BergeAugmentingPathMatching.Matching`, `Matching.matchedCount_eq_two_mul_size` |
| $M$-augmenting path predicate | `Algorithms.BergeAugmentingPathMatching.IsAugmentingPath` |
| Symmetric-difference augmentation | `Algorithms.BergeAugmentingPathMatching.augment` |
| Augmentation size increase ($\lvert M \rvert + 1$) | `Algorithms.BergeAugmentingPathMatching.augment_size` |
| Symmetric-difference augmenting path existence | `Algorithms.BergeAugmentingPathMatching.exists_augmenting_path_of_lt` |
| Berge's Augmenting Path Theorem | `Algorithms.BergeAugmentingPathMatching.berge_theorem` |
