# 2-Approximation for Minimum Vertex Cover via Maximal Matching

## Historical Context

Minimum Vertex Cover is one of Richard Karp's original 21 NP-complete problems (1972). Because no polynomial-time exact algorithm is known (unless $\mathrm{P} = \mathrm{NP}$), approximation algorithms with provable worst-case ratios are central to combinatorial optimization.

In 1974, Fanica Gavril (and independently Mihalis Yannakakis) observed an extraordinarily simple polynomial-time **2-approximation algorithm**: compute *any* maximal matching $M$ in the graph $G$, and return the set $V(M)$ of all endpoints of edges in $M$. Remarkably, despite decades of research, no polynomial-time algorithm with a constant approximation ratio strictly better than $2$ is known; under the Unique Games Conjecture (Khot–Regev 2008), beating $2 - \varepsilon$ is NP-hard.

## Theorem Statement

Let $G = (\mathrm{Fin}\,n, \mathrm{adj})$ be a finite undirected simple graph (`SimpleGraph n`, symmetric and loopless).
- A vertex list $C : \mathrm{List}\,(\mathrm{Fin}\,n)$ is a **vertex cover** (`IsVertexCover G C`) if every edge $(u, v)$ with $G.\mathrm{adj}\,u\,v = \mathrm{true}$ satisfies $u \in C \lor v \in C$.
- An edge list $M : \mathrm{List}\,(\mathrm{Fin}\,n \times \mathrm{Fin}\,n)$ is a **matching** (`IsMatching G M`) if every edge $(u, v) \in M$ is present in $G$ and the flat endpoint list $V(M) = \mathrm{endpoints}\,M$ has no duplicates (`Nodup`).
- A matching $M$ is **maximal** (`IsMaximalMatching G M`) if no edge $(u, v)$ of $G$ can be prepended to $M$ while preserving `IsMatching G`.

Then:
1. **Matching Lower Bound (`matching_le_vertex_cover`):** For *any* matching $M$ and *any* vertex cover $C$ of $G$,
   $$|M| \le |C|.$$
2. **Feasibility (`maximal_matching_endpoints_is_vertex_cover`):** If $M$ is a maximal matching in $G$, then $V(M) = \mathrm{endpoints}\,M$ is a valid vertex cover of $G$.
3. **2-Approximation Guarantee (`maximal_matching_two_approx`):** For any maximal matching $M$ and any vertex cover $C^*$ of $G$, $V(M)$ is a duplicate-free vertex cover satisfying
   $$|V(M)| = 2 |M| \le 2 |C^*|.$$
4. **Constructive Greedy Algorithm (`greedyMaximalMatching_is_maximal`, `approxVertexCover_correct`):** The greedy algorithm `approxVertexCover G` computes a maximal matching and outputs a duplicate-free vertex cover of size at most $2 |C^*|$ for every vertex cover $C^*$ of $G$.

## Proof Overview

- **Matching Lower Bound (`matching_le_hitting_set`):** By induction on $M$. For $M = (u, v) :: M'$, since $C$ covers $(u, v)$, some endpoint $w \in \{u, v\}$ lies in $C$. Because `endpoints M` is duplicate-free, $w$ does not appear in `endpoints M'`. Erasing one copy of $w$ from $C$ produces $C' = C.\mathrm{erase}\,w$ of length $|C| - 1$ that still hits every edge in $M'$. By the inductive hypothesis, $|M'| \le |C'|$, so $|M| = |M'| + 1 \le |C|$.
- **Feasibility:** Suppose for contradiction some edge $(u, v)$ of $G$ has neither $u \in V(M)$ nor $v \in V(M)$. Since $G$ is loopless, $u \ne v$, so `u :: v :: endpoints M` is duplicate-free, making $(u, v) :: M$ a valid matching—contradicting the maximality of $M$.
- **2-Approximation Guarantee:** Immediate from Feasibility, $|V(M)| = 2 |M|$ (`endpoints_length`), and the Matching Lower Bound $|M| \le |C^*|$.
- **Greedy Construction:** `greedyLoop` scans all vertex pairs `allPairs n`, adding $(u, v)$ whenever $G.\mathrm{adj}\,u\,v = \mathrm{true}$ and neither endpoint is matched yet. Induction on the scanned edge list establishes both matching preservation and that every processed edge has at least one endpoint in the final matching, yielding maximality.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.VertexCoverApprox`) |
|---|---|
| Finite undirected simple graph | `SimpleGraph` |
| Vertex cover, matching, maximal matching | `IsVertexCover`, `IsMatching`, `IsMaximalMatching`, `endpoints` |
| Matching lower bound ($\lvert M \rvert \le \lvert C \rvert$) | `matching_le_hitting_set`, `matching_le_vertex_cover` |
| Feasibility of maximal matching endpoints | `maximal_matching_endpoints_is_vertex_cover` |
| 2-Approximation guarantee | `endpoints_length`, `maximal_matching_two_approx` |
| Constructive greedy 2-approximation | `greedyMaximalMatching`, `greedyMaximalMatching_is_maximal`, `approxVertexCover`, `approxVertexCover_correct` |
