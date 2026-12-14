# Knuth–Morris–Pratt (KMP) Prefix Function & Failure-Link Soundness

## Historical Context

In 1977, Donald E. Knuth, James H. Morris Jr., and Vaughan R. Pratt published *"Fast Pattern Matching in Strings"* in the *SIAM Journal on Computing*, introducing the first linear-time $O(n + m)$ exact string-matching algorithm. The heart of the KMP algorithm is the **prefix function** (also called the *failure function*) $\pi$, which precomputes for every prefix $P[0 \dots \ell - 1]$ of the pattern $P$ the length of its longest proper border—a proper prefix that is simultaneously a suffix.

By chaining failure links $q \mapsto \pi(q)$, KMP avoids re-examining previously matched text characters and never backtracks in the text stream. The correctness of both the linear-time construction of $\pi$ and the pattern-shift rule rests on the structural theory of string borders established here.

## Theorem Statement

Let $\alpha$ be a type with decidable equality and let $P : \mathrm{Fin}\,m \to \alpha$ be a pattern of length $m$. For $1 \le \ell \le m$ and $b \in \mathbb{N}$, say that $b$ is a **proper border** of $P[0 \dots \ell - 1]$ (`IsBorder P len hlen b`) if $b < \ell$ and
$$P[i] = P[\ell - b + i] \quad \text{for all } 0 \le i < b.$$

Let `kmpPi` compute $\pi(\ell)$ via the KMP failure-link fallback recurrence (`kmpFallback` / `kmpPiTable`), and let `borderChain` enumerate the failure-link chain $[\pi(\ell), \pi(\pi(\ell)), \dots, 0]$. Then:

1. **Prefix Function Correctness (`kmpPi_spec`):** For every $1 \le \ell \le m$, $\pi(\ell)$ is a proper border of $P[0 \dots \ell - 1]$ and $\forall b,\ \mathrm{IsBorder}(P, \ell, b) \implies b \le \pi(\ell)$.
2. **Border-Chain Completeness (`borderChain_complete`):** For every $1 \le \ell \le m$, `borderChain P len hlen h1` is strictly decreasing and satisfies
   $$\forall b \in \mathbb{N},\quad b \in \mathrm{borderChain}(P, \ell) \iff \mathrm{IsBorder}(P, \ell, b).$$
3. **Shift Soundness (`kmp_shift_sound`):** For any text $T : \mathrm{Fin}\,n \to \alpha$, if $P[0 \dots q - 1]$ matches $T[s \dots s + q - 1]$ (with $1 \le q \le m$), then for every intermediate shift $s'$ with
   $$s < s' < s + (q - \pi(q)),$$
   the pattern $P$ cannot match $T$ at shift $s'$.

## Proof Overview

The proof builds on three elementary structural properties of borders:
- **Transitivity (`isBorder_trans`):** A proper border of a proper border is a proper border.
- **Nesting (`isBorder_of_lt`):** If $b_2 < b_1$ are both proper borders of $P[0 \dots \ell - 1]$, then $b_2$ is a proper border of $P[0 \dots b_1 - 1]$.
- **Extension (`isBorder_succ_elim`, `isBorder_succ_intro`):** $b + 1$ is a proper border of $P[0 \dots \ell]$ if and only if $b$ is a proper border of $P[0 \dots \ell - 1]$ and $P[b] = P[\ell]$.

From these:
- **Prefix Function Correctness:** By induction on $\ell$ and inner well-founded induction on the fallback variable $q$, `kmpFallback` maintains the invariant that $q$ is a proper border of $P[0 \dots \ell - 1]$ that upper-bounds all extendable borders $b$ (those with $P[b] = P[\ell]$). Whenever $P[q] \ne P[\ell]$, any extendable border satisfies $b < q$, hence by Nesting is a border of $P[0 \dots q - 1]$, and thus $b \le \pi(q)$.
- **Border-Chain Completeness:** Soundness follows from Transitivity; completeness follows by well-founded induction on the chain head $q$: any border $b < q$ is a border of $P[0 \dots q - 1]$ by Nesting, hence $b \le \pi(q)$ by maximality of $\pi(q)$, and lies in the remaining chain.
- **Shift Soundness:** If $P$ matched $T$ at shift $s'$ with $s < s' < s + (q - \pi(q))$, then $b := q - (s' - s)$ satisfies $\pi(q) < b < q$. Comparing the overlap $T[s' \dots s + q - 1]$ against both $P[0 \dots b - 1]$ and $P[q - b \dots q - 1]$ shows that $b$ is a proper border of $P[0 \dots q - 1]$, contradicting the maximality of $\pi(q)$.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.KmpPrefixFunction`) |
|---|---|
| Proper border of `P[0..len-1]` | `IsBorder` |
| Border transitivity, nesting, extension | `isBorder_trans`, `isBorder_of_lt`, `isBorder_succ_elim`, `isBorder_succ_intro` |
| KMP fallback loop & bottom-up table | `kmpFallback`, `kmpPiTable`, `kmpPi`, `kmpPi_lt` |
| Prefix Function Correctness | `kmpPi_spec` |
| Failure-link border chain | `borderChainFrom`, `borderChain`, `StrictlyDecreasing` |
| Border-Chain Completeness | `borderChain_complete` |
| Pattern/prefix match predicates | `MatchesAt`, `PrefixMatchesAt` |
| KMP Shift Soundness | `kmp_shift_sound` |
