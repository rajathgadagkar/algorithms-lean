# Greedy Interval Scheduling: Earliest Finish Time Optimality

## Historical Context

The **Interval Scheduling** (or *Activity Selection*) problem is the quintessential example of a greedy algorithm proved optimal by a **stays-ahead / exchange argument**, popularized in textbooks such as Kleinberg–Tardos (*Algorithm Design*, Ch. 4) and Cormen–Leiserson–Rivest–Stein (*CLRS*, Ch. 16). Given a set of half-open intervals $[s_i, f_i)$ with $s_i < f_i$, the goal is to select a maximum-cardinality subset of mutually non-overlapping intervals. While intuitive heuristics such as earliest start time or shortest duration fail, greedily selecting compatible intervals in order of **earliest finish time (EFT)** is always globally optimal.

## Theorem Statement

Let an `Interval` be a pair $(s, f) \in \mathbb{N}^2$ with $s < f$. Two intervals $a, b$ are **compatible** (`Compatible a b`) if $a.f \le b.s \lor b.f \le a.s$. A list $S$ of intervals is a **valid schedule** (`PairwiseCompatible S`) if all pairs of distinct entries in $S$ are compatible, and an **ordered chain** (`IsChain S`) if consecutive entries satisfy $a_i.f \le a_{i+1}.s$.

The **Earliest-Finish-Time (EFT) greedy algorithm** (`greedySchedule xs`) sorts `xs` in non-decreasing order of finish time (`sortByFinish xs`) and scans left-to-right, adding each interval whose start time is at least the finish time of the most recently selected interval.

**Theorem (EFT Greedy Optimality).** For any list of intervals `xs`, let $G = \mathrm{greedySchedule}(xs)$. Then:
1. *(Subset)* Every interval in $G$ belongs to `xs`.
2. *(Validity)* $G$ is pairwise compatible (`PairwiseCompatible G`).
3. *(Maximum Cardinality)* For every valid schedule $S$ drawn from `xs`, $|S| \le |G|$.
4. *(Stays-Ahead Invariant)* For every ordered chain $S$ drawn from `xs`, $|S| \le |G|$ and for every $0 \le i < |S|$,
   $$G[i].\mathrm{finish} \le S[i].\mathrm{finish}.$$

## Proof Overview

1. **Chain Normalization (`sortByFinish_isChain`):** If $S$ is pairwise compatible, then sorting $S$ by finish time yields an `IsChain` of the same length: whenever $a$ and $b$ are compatible and $a.f \le b.f$, we cannot have $b.f \le a.s$ (since $a.s < a.f \le b.f$), so necessarily $a.f \le b.s$.
2. **Validity of Greedy (`greedySchedule_valid`):** By induction on `greedyAux`, every interval added after a threshold $t$ starts at or after $t$ (`greedyAux_start_ge`), so `greedyAux` produces an `IsChain` (`greedyAux_isChain`), which is automatically `PairwiseCompatible` (`isChain_pairwiseCompatible`).
3. **Stays-Ahead & Exchange Induction (`greedyAux_stays_ahead`):** We prove by structural induction on a finish-sorted list $L$ that for any threshold $f$ and any chain $S \subseteq L$ starting at or after $f$, $|S| \le |\mathrm{greedyAux}(f, L)|$ and at every index $i < |S|$, the $i$-th greedy interval finishes no later than $S[i]$:
   - If greedy picks the head interval $x$ of $L$ and $S = a :: as$, then $x.f \le a.f$ (because $L$ is sorted by finish time and $a \in L$). Every interval $c \in as$ satisfies $x.f \le a.f \le c.s < c.f$, so $c \ne x$ (hence $as \subseteq \mathrm{rest}$) and $as$ starts at or after $x.f$. Applying the induction hypothesis to $\mathrm{rest}$ with threshold $x.f$ and chain $as$ yields both $|S| \le |G|$ and the pointwise stays-ahead inequality.
   - If greedy skips $x$ because $t > x.s$, then every $c \in S$ satisfies $t \le c.s$, so $c \ne x$, hence $S \subseteq \mathrm{rest}$, and the induction hypothesis applies directly.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Symbol (`Algorithms.IntervalScheduling`) |
|---|---|
| Valid interval $[s, f)$ with $s < f$ | `Interval` |
| Non-overlapping compatibility | `Compatible`, `PairwiseCompatible` |
| Ordered non-overlapping chain | `IsChain` |
| Finish-time sorting | `sortByFinish`, `SortedByFinish` |
| EFT greedy algorithm | `greedyAux`, `greedySchedule` |
| Chain normalization of valid schedules | `sortByFinish_isChain` |
| Validity of greedy schedule | `greedySchedule_valid` |
| Stays-ahead / exchange induction | `greedyAux_stays_ahead` |
| Main EFT optimality theorem | `greedySchedule_optimal` |
