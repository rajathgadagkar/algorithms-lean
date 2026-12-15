# Aho–Corasick Automaton: Failure-Link Longest-Suffix Invariant & Output-Chain Completeness

## Historical Context

Alfred V. Aho and Margaret J. Corasick introduced their multi-pattern string-matching automaton in 1975 (*Efficient String Matching: An Aid to Bibliographic Search*, Communications of the ACM). Given a finite dictionary $D$ of patterns, the automaton builds a trie whose states are the prefixes of patterns in $D$, augmented with *failure links* mapping each state $u$ to the longest proper suffix of $u$ that is also a state. During a single linear scan of a text $T$, following failure links whenever a character transition is absent maintains the invariant that the current state is the longest suffix of the prefix read so far that belongs to the trie, and enumerating the iterated failure chain from that state recovers every dictionary pattern matching at the current position.

## Theorem Statement

Let $\alpha$ be an alphabet with decidable equality (`[DecidableEq α]`) and let $D : \mathrm{List}\,(\mathrm{List}\,\alpha)$ be a finite dictionary of patterns.
- `IsPrefix u v` holds if $\exists r,\; u \mathbin{+\!+} r = v$; `IsSuffix u v` holds if $\exists l,\; l \mathbin{+\!+} u = v$; `IsProperSuffix u v` holds if `IsSuffix u v ∧ u.length < v.length`.
- `IsState D u` holds if `u = [] ∨ ∃ P ∈ D, IsPrefix u P`, representing the prefix-closed trie state set $\mathrm{States}(D)$.
- `longestSuffixState D w` computes the longest suffix of $w$ belonging to $\mathrm{States}(D)$.
- `fail D u` maps `[]` to `[]` and `a :: w` to `longestSuffixState D w` (the longest proper suffix of `a :: w` in $\mathrm{States}(D)$).
- `step D q c` transitions from state `q` on character `c` by returning `q ++ [c]` if it is in $\mathrm{States}(D)$, and otherwise recursively following `fail D q` until a valid transition or the root `[]` is reached.
- `run D T := T.foldl (step D) []` runs the automaton on text `T` from the root `[]`.
- `InFailChain D q u` holds if $\exists n \in \mathbb{N},\; \mathrm{failIter}\,D\,n\,q = u$.

**Theorem 1 (Longest-Suffix State Invariant — `run_eq_longestSuffixState` & `run_longest_suffix_invariant`).**
For every text $T : \mathrm{List}\,\alpha$, `run D T = longestSuffixState D T`. Equivalently:
1. `IsState D (run D T)`,
2. `IsSuffix (run D T) T`, and
3. For every $v$ with `IsSuffix v T` and `IsState D v`, `IsSuffix v (run D T)` and `v.length ≤ (run D T).length`.

**Theorem 2 (Output-Chain Completeness — `inFailChain_iff_isSuffix` & `output_chain_completeness`).**
1. For any state $u \in \mathrm{States}(D)$ and any $q$, `InFailChain D q u ↔ IsSuffix u q`.
2. For every pattern $P \in D$ and text $T$,
   $$\mathrm{IsSuffix}\,P\,T \iff \mathrm{InFailChain}\,D\,(\mathrm{run}\,D\,T)\,P.$$

## Proof Overview

- **State Set & Longest Suffix State (`longestSuffixState_isState`, `longestSuffixState_isSuffix`, `longestSuffixState_maximal`, `longestSuffixState_eq_of_spec`):** By structural recursion on $w$, `longestSuffixState D w` strips leading characters until `isStateBool D` holds (which is equivalent to `IsState D` via `isStateBool_eq_true_iff`). Because `IsSuffix` is antisymmetric (`isSuffix_antisymm`), any state that is a suffix of $w$ and contains all other state-suffixes of $w$ must equal `longestSuffixState D w`.
- **Single-Step Correctness (`step_eq_longestSuffixState`):** Termination of `step D q c` is proved by well-founded recursion on `q.length`, using `longestSuffixState_length_le`. By induction on an upper bound `n ≥ q.length`, if `q ++ [c]` is a state then it is trivially the longest state-suffix of `q ++ [c]`; otherwise `q = a :: w` cannot extend by `c`, so any non-empty state-suffix `v = v' ++ [c]` of `(a :: w) ++ [c]` has `v'` a state (by prefix-closure `isState_prefix_closed`) and a suffix of `w`, hence a suffix of `longestSuffixState D w = fail D (a :: w)`. Thus `step D q c = longestSuffixState D (q ++ [c])`.
- **Multi-Step Invariant (`foldl_step_eq_longestSuffixState`, `run_eq_longestSuffixState`, `run_longest_suffix_invariant`):** Using `longestSuffixState_append_singleton`, folding `step D` over `T` starting from `longestSuffixState D P` yields `longestSuffixState D (P ++ T)`. Instantiating $P = []$ gives `run D T = longestSuffixState D T`, immediately yielding Theorem 1.
- **Fail-Chain Characterization & Output Completeness (`inFailChain_iff_isSuffix`, `output_chain_completeness`):** Forward direction follows by induction on iteration count (`failIter_isSuffix`). Conversely, by induction on `q.length`, if $u \in \mathrm{States}(D)$ is a proper suffix of $q$, then `fail_maximal` gives `IsSuffix u (fail D q)` with `(fail D q).length < q.length`, placing $u$ on the fail-chain of $q$. For any $P \in D$, `isState_of_mem` gives $P \in \mathrm{States}(D)$, so `IsSuffix P T` iff `IsSuffix P (run D T)` (by Theorem 1) iff `InFailChain D (run D T) P`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration in `Theorem.lean` |
|---|---|
| Prefix, suffix, proper suffix | `IsPrefix`, `IsSuffix`, `IsProperSuffix` |
| Prefix-closed trie states $\mathrm{States}(D)$ | `IsState`, `isStateBool`, `isState_prefix_closed` |
| Longest suffix in $\mathrm{States}(D)$ | `longestSuffixState`, `longestSuffixState_maximal` |
| Failure link `fail(u)` | `fail`, `fail_isState`, `fail_isProperSuffix`, `fail_maximal` |
| Automaton transition & execution | `step`, `run`, `step_eq_longestSuffixState` |
| Longest-suffix state equation & invariant | `Algorithms.AhoCorasick.run_eq_longestSuffixState`, `Algorithms.AhoCorasick.run_longest_suffix_invariant` |
| Iterated failure chain | `failIter`, `InFailChain`, `Algorithms.AhoCorasick.inFailChain_iff_isSuffix` |
| Output-chain completeness | `Algorithms.AhoCorasick.output_chain_completeness` |
