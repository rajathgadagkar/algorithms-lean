# Theorem 55: Exponential (Galloping) Search — Unbounded Correctness & $O(\log i)$ Bound

## Historical Context

Standard binary search requires a known finite upper bound $n$ on the search space and always performs $\Theta(\log n)$ comparisons, even when the target occurs near the start of the array or the search space is unbounded ($\mathbb{N}$). **Jon Louis Bentley and Andrew Chi-Chih Yao** (1976, *"An Almost Optimal Algorithm for Unbounded Searching"*, *Information Processing Letters* 5(3):82–87) introduced **exponential (galloping) search**: double a probe index $b = 1, 2, 4, \dots$ until $f(b) \ge \mathrm{target}$, then perform binary search on the bracket $[b/2, b + 1)$. This yields an **output-sensitive** $O(\log i)$ query complexity depending only on the target's position $i$, and forms the core primitive behind Timsort's galloping merge and adaptive set intersection.

---

## Theorem Statement

Let $f : \mathbb{N} \to \mathbb{N}$ be monotone (`Monotone f`: $x \le y \implies f(x) \le f(y)$), and let `natLog2 n` denote $\lfloor \log_2 n \rfloor$ (with `natLog2 0 = 0`). Define `expSearch f target fuel : Option Nat × Nat` returning `(result, totalProbes)`:
- Check `f 0`: if `f 0 = target`, return `(some 0, 1)`; if `target < f 0`, return `(none, 1)`.
- Otherwise run `gallopAux f target 1 (fuel + 1)` doubling `bound = 1, 2, 4, ...` until `target ≤ f bound`, obtaining `(b, gp)`.
- Run `binSearch f target (b / 2) (b + 1)` obtaining `(res, bp)`, and return `(res, 1 + gp + bp)`.

1. **Soundness (`expSearch_sound`):** For any `f, target, fuel, idx`, if `(expSearch f target fuel).1 = some idx`, then `f idx = target`.
2. **Completeness & Equivalence (`expSearch_complete`, `expSearch_iff`):** If `f` is monotone and `target ≤ f u` for some `u ≤ 2 ^ fuel`, then
   $$(\exists\,\mathrm{idx},\; (\mathrm{expSearch}\; f\; \mathrm{target}\; \mathrm{fuel}).1 = \mathrm{some}\;\mathrm{idx} \land f(\mathrm{idx}) = \mathrm{target}) \iff (\exists\,i,\; f(i) = \mathrm{target}).$$
3. **Output-Sensitive $O(\log i)$ Query Bound (`expSearch_probes_le`):** If `f` is monotone and $i$ is the first index with $f(i) \ge \mathrm{target}$ (i.e. `target ≤ f i` and `∀ j < i, f j < target`) with $i \le 2^{\mathrm{fuel}}$, then
   $$(\mathrm{expSearch}\; f\; \mathrm{target}\; \mathrm{fuel}).2 \le 2 \cdot \mathrm{natLog2}(i + 1) + 4.$$

---

## Proof Overview

- **Binary Search Analysis (`binSearch_sound`, `binSearch_complete`, `binSearch_probes_le`):** By strong induction on interval length $d = \mathrm{hi} - \mathrm{lo}$, each probe halves the remaining interval to length $\le \lfloor d / 2 \rfloor$, yielding soundness, completeness on monotone functions, and a probe bound of $\mathrm{natLog2}(\mathrm{hi} - \mathrm{lo}) + 1$.
- **Galloping Invariant (`gallopAux_spec`):** Induction on `fuel` shows that starting from `bound = 2^k` with $2^k / 2 < i \le 2^{k + \mathrm{fuel}}$, `gallopAux` stops at the unique $2^m$ satisfying $2^m / 2 < i \le 2^m$ after exactly $m - k + 1$ probes.
- **Combining the Two Phases:** For $i \ge 1$ and stopping exponent $m$:
  - If $m = 0$, the interval $[0, 2)$ has length $2$, giving at most $1 + 1 + 2 = 4 \le 2 \cdot \mathrm{natLog2}(i + 1) + 4$ probes.
  - If $m = m' + 1$, then $2^{m'} < i$, so $m' \le \mathrm{natLog2}(i + 1)$ (giving `gp ≤ natLog2 (i + 1) + 2`) and the binary search interval $[2^{m'}, 2^{m'+1} + 1)$ has length $2^{m'} + 1 \le i + 1$ (giving `bp ≤ natLog2 (i + 1) + 1`). Summing `1 + gp + bp` yields `≤ 2 * natLog2 (i + 1) + 4`.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Exponential Search Soundness | `Algorithms.ExponentialGallopingSearch.expSearch_sound` |
| Exponential Search Completeness | `Algorithms.ExponentialGallopingSearch.expSearch_complete` |
| Soundness & Completeness Equivalence | `Algorithms.ExponentialGallopingSearch.expSearch_iff` |
| Output-Sensitive $O(\log i)$ Query Bound | `Algorithms.ExponentialGallopingSearch.expSearch_probes_le` |
