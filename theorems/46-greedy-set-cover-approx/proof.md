# Greedy Set Cover: $H_n$-Approximation Guarantee

## Historical Context

The **Set Cover** problem is one of Richard Karp's original 21 NP-complete problems (1972): given a finite universe $U$ of size $n$ and a collection $\mathcal{S}$ of subsets of $U$, find a subcollection of minimum cardinality whose union is $U$.

In 1974, David S. Johnson (and independently László Lovász in 1975) proved that the natural **greedy algorithm**—repeatedly selecting the subset that covers the maximum number of currently uncovered elements—achieves an approximation ratio of $H_n = \sum_{i=1}^n \frac{1}{i} \le \ln n + 1$. Václav Chvátal (1979) generalized this analysis to weighted set cover via a clean charging (dual-fitting) argument. Remarkably, Feige (1998) and Dinur–Steurer (2014) proved that unless $\mathrm{P} = \mathrm{NP}$, no polynomial-time algorithm can approximate Set Cover to within $(1 - \varepsilon)\ln n$ for any $\varepsilon > 0$, making the greedy $H_n$-approximation essentially best possible.

## Theorem Statement

Let $U = \mathrm{Fin}\,n$, let `sets : List (Fin n → Bool)` be a finite family of subsets, and let `NNRat` be exact non-negative rationals (`num / den` with `den > 0`) with the $k$-th harmonic number `harmonic k` $= H_k = \sum_{i=1}^k \frac{1}{i}$.
- A subcollection `C : List (Fin n → Bool)` is a valid cover (`IsCover C`) if every $x \in \mathrm{Fin}\,n$ satisfies $S(x) = \mathsf{true}$ for some $S \in C$.
- `greedySetCover sets` repeatedly picks `bestSet sets covered` (maximizing the number `newCov S covered` of newly covered elements) until all elements of $\mathrm{Fin}\,n$ are covered.

Then:
1. **Feasibility (`greedySetCover_feasible`):** If `IsCover sets`, then `greedySetCover sets` returns a valid cover of $\mathrm{Fin}\,n$ consisting solely of subsets from `sets`.
2. **Averaging & Charging Bound (`greedy_step_averaging`, `one_step_charging_bound`, `greedyLoop_charging_bound`):** Whenever `r` elements remain uncovered and `opt ⊆ sets` is a valid cover, the greedy step covers `c` new elements with $r \le |\mathrm{opt}| \cdot c$, so
   $$1 + |\mathrm{opt}| \cdot H_{r - c} \le |\mathrm{opt}| \cdot H_r,$$
   and by induction over all remaining greedy steps, $|\mathrm{greedyLoop}| \le |\mathrm{opt}| \cdot H_r$ in exact `NNRat`.
3. **$H_n$-Approximation Guarantee (`greedySetCover_harmonic_approx`):** For every valid cover `opt ⊆ sets`,
   $$|\mathrm{greedySetCover}(\mathrm{sets})| \le H_n \cdot |\mathrm{opt}|$$
   in exact `NNRat`.

## Proof Overview

- **Exact Non-Negative Rationals (`NNRat`):** Represented as pairs `(num, den)` with `den > 0`, ordered by cross-multiplication (`a.num * b.den ≤ b.num * a.den`). We establish reflexivity, transitivity, monotonicity of addition and multiplication, and the harmonic split identity $H_a + \sum_{i=1}^c \frac{1}{a+i} \le H_{a+c}$.
- **Pigeonhole / Averaging (`greedy_step_averaging`):** Because `opt` covers all $r$ currently uncovered elements, summing `newCov T covered` over $T \in \mathrm{opt}$ yields at least $r$. Since the greedy choice `bestSet` maximizes `newCov` over `sets ⊇ opt`, $r \le |\mathrm{opt}| \cdot c$ where $c = \mathrm{newCov}(\mathrm{bestSet}, \mathrm{covered})$.
- **One-Step Charging Bound (`one_step_charging_bound`):** Each of the $c$ unit fractions in $H_r - H_{r-c} = \sum_{j=r-c+1}^r \frac{1}{j}$ is at least $\frac{1}{r}$, so $\frac{c}{r} \le H_r - H_{r-c}$. Multiplying by $|\mathrm{opt}|$ and applying $r \le |\mathrm{opt}| \cdot c$ yields $1 \le |\mathrm{opt}| \cdot \frac{c}{r} \le |\mathrm{opt}| \cdot (H_r - H_{r-c})$, i.e. $1 + |\mathrm{opt}| \cdot H_{r-c} \le |\mathrm{opt}| \cdot H_r$.
- **Feasibility & $H_n$ Guarantee:** Each greedy iteration strictly decreases `uncoveredCount` by $c \ge 1$, so `greedyLoop` terminates within $n$ steps with all elements covered. Inducting on the fuel bound and applying `one_step_charging_bound` at each step yields `NNRat.ofNat (greedySetCover sets).length ≤ harmonic n * NNRat.ofNat opt.length`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.GreedySetCoverApprox`) |
|---|---|
| Exact non-negative rationals & $H_k$ | `NNRat`, `harmonic`, `harmonicDiff` |
| Finite Set Cover & greedy algorithm | `IsCover`, `uncoveredCount`, `newCov`, `bestSet`, `greedyLoop`, `greedySetCover` |
| Pigeonhole / averaging lemma | `greedy_step_averaging` |
| One-step harmonic charging inequality | `one_step_charging_bound` |
| Feasibility of greedy set cover | `greedySetCover_feasible` |
| Inductive charging bound & $H_n$-approximation | `greedyLoop_charging_bound`, `greedySetCover_harmonic_approx` |
