# Trie (Prefix Tree): Exact Dictionary Semantics & Prefix Characterization

## Historical Context

The trie (prefix tree) data structure was first described by René de la Briandais in 1959 (*"File Searching Using Variable Length Keys"*, *Western Joint Computer Conference*) and named *"trie"* (from re**trie**val) by Edward Fredkin in 1960 (*"Trie Memory"*, *Communications of the ACM*, 3(9):490–499). By sharing common prefixes along root-to-node paths, tries support dictionary lookup, insertion, deletion, and prefix queries in time proportional to the length of the query string—independent of the number of stored keys.

## Theorem Statement

Let $\alpha$ be any type with decidable equality (`[DecidableEq α]`). Define `Trie α` as the inductive type `node (isEnd : Bool) (children : List (α × Trie α))`, together with `empty`, `isEmpty`, `member`, `insert`, pruning `delete`, `hasPrefix`, and the structural well-formedness predicate `Pruned` (every child stored in any node's child list is non-empty and recursively `Pruned`).

Then:

1. **Exact Insertion Semantics (`member_insert`):**
   For all $w, u : \mathrm{List}\,\alpha$ and $t : \mathrm{Trie}\,\alpha$,
   $$\mathrm{member}(\mathrm{insert}(w, t), u) = \mathrm{true} \iff u = w \lor \mathrm{member}(t, u) = \mathrm{true}.$$
2. **Exact Deletion Semantics (`member_delete`):**
   For all $w, u : \mathrm{List}\,\alpha$ and $t : \mathrm{Trie}\,\alpha$,
   $$\mathrm{member}(\mathrm{delete}(w, t), u) = \mathrm{true} \iff u \neq w \land \mathrm{member}(t, u) = \mathrm{true}.$$
3. **Pruned Invariant Preservation (`pruned_empty`, `pruned_insert`, `pruned_delete`):**
   `empty` satisfies `Pruned`, and both `insert` and `delete` preserve `Pruned`.
4. **Exact Prefix Characterization (`hasPrefix_iff_exists_suffix`):**
   For every pruned trie $t$ (`Pruned t`) and every prefix $p : \mathrm{List}\,\alpha$,
   $$\mathrm{hasPrefix}(p, t) = \mathrm{true} \iff \exists s : \mathrm{List}\,\alpha,\; \mathrm{member}(t, p \mathbin{+\!+} s) = \mathrm{true}.$$

## Proof Overview

- **Child-Map Algebra:** `lookupChild_setChild` and `lookupChild_removeChild` establish exact lookup behavior after inserting/updating or removing a child entry in `List (α × Trie α)`, without requiring duplicate-freeness of the association list.
- **Dictionary Semantics:** `member_insert` and `member_delete` proceed by structural induction on the target word $w$, dispatching on whether the first character of $u$ matches the first character of $w$. In `member_delete`, when deleting a child yields an empty subtrie (`isEmpty child' = true`), `member_of_isEmpty` guarantees that removing the child key from the parent preserves exact membership.
- **Prefix Characterization:** Because `delete` prunes empty subtries on the way up, `Pruned` is preserved by `empty`, `insert`, and `delete`. By structural induction on `Pruned t`, `exists_member_of_not_isEmpty` shows that any non-empty pruned trie contains at least one word (either `[]` if `isEnd = true`, or `k :: s` via the first child `(k, child)`). Induction on the prefix $p$ then yields `hasPrefix_iff_exists_suffix`.

## Lean 4 Formalization Mapping

| Mathematical Concept | Lean 4 Declaration (`Algorithms.TriePrefixTree`) |
|---|---|
| Trie inductive type & emptiness | `Trie`, `empty`, `isEmpty` |
| Child association-list operations | `lookupChild`, `setChild`, `removeChild` |
| Dictionary & prefix operations | `member`, `insert`, `delete`, `hasPrefix` |
| Pruned well-formedness predicate | `Pruned` |
| Insertion & deletion semantics | `member_insert`, `member_delete` |
| Pruned invariant preservation | `pruned_empty`, `pruned_insert`, `pruned_delete` |
| Non-empty witness & prefix theorem | `exists_member_of_not_isEmpty`, `hasPrefix_iff_exists_suffix` |
