# Max-Flow Min-Cut Theorem & Ford–Fulkerson Augmenting Paths

## Historical Context

Independently proved in 1956 by Lester R. Ford Jr. and Delbert R. Fulkerson (*"Maximal Flow through a Network"*, *Canadian Journal of Mathematics*) and by Peter Elias, Amiel Feinstein, and Claude E. Shannon (*"A Note on the Maximum Flow Through a Network"*, *IRE Transactions on Information Theory*), the Max-Flow Min-Cut Theorem is one of the cornerstone duality theorems of combinatorial optimization. Together with the Ford–Fulkerson augmenting-path method, it establishes both strong LP duality for network flows and the integrality theorem: when capacities are integers, a maximum integer flow exists whose value equals the minimum $s$-$t$ cut capacity.

## Theorem Statement

Let $N = (V, \mathrm{cap}, s, t)$ be a finite flow network on $V = \{0, \dots, n - 1\}$ (`Fin n`) with integer capacities $\mathrm{cap}(u, v) \in \mathbb{N}$ and distinct source $s \neq t$.

- A **valid integer flow** $f : V \times V \to \mathbb{Z}$ satisfies:
  1. **Skew-symmetry:** $f(u, v) = -f(v, u)$ for all $u, v \in V$;
  2. **Capacity constraint:** $f(u, v) \le \mathrm{cap}(u, v)$ for all $u, v \in V$;
  3. **Flow conservation:** $\sum_{u \in V} f(v, u) = 0$ for all $v \notin \{s, t\}$.
- The **flow value** is $|f| = \sum_{v \in V} f(s, v)$.
- An **$s$-$t$ cut** is $S : V \to \{\mathrm{false}, \mathrm{true}\}$ with $S(s) = \mathrm{true}$ and $S(t) = \mathrm{false}$, with **cut capacity** $c(S) = \sum_{u \in S} \sum_{v \notin S} \mathrm{cap}(u, v)$.
- The **residual graph** has directed edge $(u, v)$ iff $\mathrm{resCap}(u, v) = \mathrm{cap}(u, v) - f(u, v) > 0$.

**Theorem (Ford–Fulkerson 1956, Elias–Feinstein–Shannon 1956).**
1. **Flow–Cut Identity & Weak Duality (`flowValue_eq_netFlow`, `weak_duality`):** For every valid flow $f$ and every $s$-$t$ cut $S$, $|f| = \sum_{u \in S} \sum_{v \notin S} f(u, v) \le c(S)$.
2. **Augmenting Path Lemma (`augment_flow`):** If $t$ is reachable from $s$ in the residual graph of a valid integer flow $f$, then there exists a valid integer flow $f'$ with $|f'| = |f| + 1$.
3. **Max-Flow Min-Cut Optimality (`no_augmenting_path_implies_max_flow_min_cut`):** If $t$ is not reachable from $s$ in the residual graph of $f$, then the residual-reachable set $S = \{v \in V : s \leadsto_{\mathrm{res}} v\}$ is an $s$-$t$ cut with $|f| = c(S)$; consequently $f$ is a maximum flow and $S$ is a minimum $s$-$t$ cut.
4. **Existence & Integrality (`max_flow_min_cut_existence`):** Every finite integer-capacity flow network admits a maximum integer flow $f$ and a minimum $s$-$t$ cut $S$ achieving $|f| = c(S)$.

## Proof Overview

1. **Flow–Cut Identity & Weak Duality:**
   Summing $\sum_v f(u, v)$ over $u \in S$ collapses to $|f|$ by flow conservation on $S \setminus \{s\}$ (since $t \notin S$). Splitting the inner sum into $v \in S$ and $v \notin S$, the internal $S \times S$ sum vanishes by skew-symmetry (`sumFin_skew_zero`), yielding $|f| = \mathrm{netFlow}(f, S)$. Termwise comparison $f(u, v) \le \mathrm{cap}(u, v)$ immediately gives $|f| \le c(S)$.

2. **Augmenting Path Lemma:**
   Any residual path from $s$ to $t$ shortcuts to a simple (`Nodup`) path $p = [v_0, \dots, v_k]$ (`exists_simpleResPath`). Define `pathDelta p u v` by summing $+1$ on forward edges $(v_i, v_{i+1})$ and $-1$ on reverse edges $(v_{i+1}, v_i)$. By induction on $p$ (`simpleResPath_delta_props`):
   - `pathDelta p` is skew-symmetric;
   - row sums telescope to $\mathbf{1}_{u = s} - \mathbf{1}_{u = t}$, preserving flow conservation at all $v \notin \{s, t\}$ and increasing $|f|$ by $1$;
   - because $p$ is `Nodup`, `pathDelta p u v ≤ 0` except on edges $(u, v)$ of $p$, where `pathDelta p u v = 1` and $\mathrm{cap}(u, v) - f(u, v) \ge 1$, preserving capacity bounds.

3. **No-Augmenting-Path Cut & Existence:**
   When $t$ is unreachable from $s$ in the residual graph, the reachable set $S$ satisfies $s \in S$ and $t \notin S$. For every $u \in S$ and $v \notin S$, $(u, v)$ cannot be a residual edge, so $\mathrm{cap}(u, v) - f(u, v) \le 0$, which with $f(u, v) \le \mathrm{cap}(u, v)$ forces $f(u, v) = \mathrm{cap}(u, v)$. Thus $|f| = \mathrm{netFlow}(f, S) = c(S)$, certifying optimality of both $f$ and $S$ by weak duality. Finally, starting from `zeroFlow` (value $0$) and inducting on the non-negative integer slack $c(\{s\}) - |f|$ yields a maximum integer flow and minimum cut achieving equality.

## Lean 4 Formalization Mapping

| Concept / Theorem | Lean 4 Identifier |
|---|---|
| Finite summation over `Fin n` | `Algorithms.MaxFlowMinCut.sumFin`, `sumFin_skew_zero` |
| Flow network, valid flow, $s$-$t$ cut | `FlowNetwork`, `IsValidFlow`, `IsSTCut` |
| Flow value, net flow, cut capacity | `flowValue`, `netFlow`, `cutCap` |
| Flow–Cut Identity | `Algorithms.MaxFlowMinCut.flowValue_eq_netFlow` |
| Weak Duality | `Algorithms.MaxFlowMinCut.weak_duality` |
| Residual graph & simple residual paths | `resCap`, `resAdj`, `ResReachable`, `SimpleResPath` |
| Augmenting Path Lemma | `Algorithms.MaxFlowMinCut.augment_flow` |
| No-augmenting-path optimality | `Algorithms.MaxFlowMinCut.no_augmenting_path_implies_max_flow_min_cut` |
| Max-Flow Min-Cut Existence Theorem | `Algorithms.MaxFlowMinCut.max_flow_min_cut_existence` |
