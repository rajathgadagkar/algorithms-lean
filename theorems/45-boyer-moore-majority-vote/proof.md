# Boyer–Moore Majority Vote Algorithm: Linear-Time $O(1)$-Space Correctness

## Historical Context

The majority vote problem—finding an element that occurs strictly more than $n/2$ times in a sequence of length $n$, if one exists—was solved in linear time $O(n)$ and constant auxiliary space $O(1)$ by Robert S. Boyer and J Strother Moore in 1981 (originally published as a technical report and later in *Automated Reasoning: Essays in Honor of Woody Bledsoe*, 1991). Notably, Boyer and Moore mechanically verified their algorithm using the Nqthm (Boyer–Moore) theorem prover, making it one of the earliest landmark examples of machine-checked algorithm verification.

## Theorem Statement

Let $\alpha$ be any type with decidable equality (`[DecidableEq α]`) and let $xs : \mathrm{List}\ \alpha$. Let $\mathrm{count}(x, xs)$ denote the number of occurrences of $x$ in $xs$.

The first pass maintains a state $(\mathrm{cand}, c) : \mathrm{Option}\ \alpha \times \mathbb{N}$ updated on each element $a$ by:
$$
\mathrm{boyerMooreStep}((\mathrm{cand}, c), a) =
\begin{cases}
(\mathrm{some}\ a, 1) & \text{if } c = 0, \\
(\mathrm{some}\ a, c + 1) & \text{if } c > 0 \text{ and } \mathrm{cand} = \mathrm{some}\ a, \\
(\mathrm{cand}, c - 1) & \text{otherwise.}
\end{cases}
$$
Let $\mathrm{boyerMoorePass}(xs)$ be the final state after scanning $xs$ from $(\mathrm{none}, 0)$, let $\mathrm{boyerMooreCandidate}(xs)$ return $\mathrm{none}$ if $c = 0$ and $\mathrm{cand}$ otherwise, and let $\mathrm{boyerMooreMajority}(xs)$ perform a second pass verifying $2 \cdot \mathrm{count}(m, xs) > |xs|$ for the candidate $m$.

**Theorem (Boyer–Moore Majority Vote Correctness).** For every list $xs : \mathrm{List}\ \alpha$:
1. **Pairing/Cancellation Invariant:** Let $(\mathrm{cand}, c) = \mathrm{boyerMoorePass}(xs)$. Then $c \le |xs|$ and for all $x : \alpha$,
   $$2 \cdot \mathrm{count}(x, xs) \le |xs| + \begin{cases} c & \text{if } \mathrm{cand} = \mathrm{some}\ x, \\ 0 & \text{otherwise.} \end{cases}$$
2. **Candidate Necessity:** If $2 \cdot \mathrm{count}(m, xs) > |xs|$, then $\mathrm{boyerMooreCandidate}(xs) = \mathrm{some}\ m$.
3. **Full Soundness and Completeness:** For every $m : \alpha$,
   $$\mathrm{boyerMooreMajority}(xs) = \mathrm{some}\ m \iff 2 \cdot \mathrm{count}(m, xs) > |xs|.$$

## Proof Overview

The proof uses a strengthened prefix loop invariant `BoyerMooreInv pref (cand, c)`:
1. $c \le |\mathrm{pref}|$;
2. if $\mathrm{cand} = \mathrm{some}\ x$, then $2 \cdot \mathrm{count}(x, \mathrm{pref}) \le |\mathrm{pref}| + c$;
3. if $\mathrm{cand} \neq \mathrm{some}\ x$, then $2 \cdot \mathrm{count}(x, \mathrm{pref}) + c \le |\mathrm{pref}|$.

Intuitively, the processed prefix decomposes into $c$ unpaired occurrences of $\mathrm{cand}$ together with $(|\mathrm{pref}| - c)/2$ canceled pairs of distinct elements; any element $x \neq \mathrm{cand}$ can appear at most once per canceled pair, giving $2 \cdot \mathrm{count}(x, \mathrm{pref}) \le |\mathrm{pref}| - c$.

- **Base case (`boyerMooreInv_nil`):** For `pref = []` and `(none, 0)`, all three inequalities hold trivially.
- **Inductive step (`boyerMooreInv_step`):** Appending $a$ to `pref` preserves `BoyerMooreInv` across all three branches ($c = 0$, $c > 0 \land \mathrm{cand} = \mathrm{some}\ a$, and $c > 0 \land \mathrm{cand} \neq \mathrm{some}\ a$).
- **Invariant & Necessity (`boyerMoorePass_invariant`, `boyerMooreCandidate_of_majority`):** Structural induction over the remaining input yields `BoyerMooreInv xs (boyerMoorePass xs)`. If $2 \cdot \mathrm{count}(m, xs) > |xs|$, clause (3) rules out $\mathrm{cand} \neq \mathrm{some}\ m$ and clause (2) forces $c > 0$, so $\mathrm{boyerMooreCandidate}(xs) = \mathrm{some}\ m$.
- **Two-pass correctness (`boyerMooreMajority_iff`):** Combining candidate necessity with the explicit second-pass count check establishes both soundness and completeness.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Element multiplicity | `Algorithms.BoyerMooreMajorityVote.count` |
| Single-step transition | `Algorithms.BoyerMooreMajorityVote.boyerMooreStep` |
| First pass & candidate | `boyerMoorePassAux`, `boyerMoorePass`, `boyerMooreCandidate` |
| Two-pass majority algorithm | `Algorithms.BoyerMooreMajorityVote.boyerMooreMajority` |
| Strengthened pairing invariant | `Algorithms.BoyerMooreMajorityVote.BoyerMooreInv` |
| Pairing/cancellation invariant theorem | `Algorithms.BoyerMooreMajorityVote.boyerMoorePass_invariant` |
| Candidate necessity | `Algorithms.BoyerMooreMajorityVote.boyerMooreCandidate_of_majority` |
| Majority uniqueness | `Algorithms.BoyerMooreMajorityVote.majority_unique` |
| Two-pass soundness & completeness | `Algorithms.BoyerMooreMajorityVote.boyerMooreMajority_iff` |
