# Bondy's lower bound for pancyclic graphs, in Lean 4

A machine-checked proof of the lower bound in
[Erdős Problem #1016](https://www.erdosproblems.com/1016).

## The statement

A graph on n vertices is **pancyclic** if it has a cycle of every length 3, 4, …, n. Write
n + h(n) for the least number of edges of a pancyclic graph on n vertices. Then, for n ≥ 3,

  **h(n) ≥ log₂(n − 1) − 1.**

Bondy stated this in 1971 without proof. Erdős asked whether the stronger bound
h(n) ≥ log₂ n + log* n − O(1) holds. That question is still open.

## The proof

Take a Hamiltonian cycle v₀ v₁ … v_{n−1} v₀. Drop one edge to get a path P with n − 1 edges.
Call the other e − n + 1 edges of the graph *extra*.

1. In the edge set of any cycle, every vertex meets 0 or 2 edges. Call such a set *even*.
2. The symmetric difference of two even sets is even.
3. An even set made only of path edges is empty. The first vertex of the path meets at most one
   edge of the set, so it meets none. Then the same holds for the second vertex, and so on.
4. So two cycles that use the same extra edges are the same cycle.
5. Cycles of the n − 2 lengths 3, …, n are different, so they use n − 2 different nonempty sets of
   extra edges. Hence n − 2 ≤ 2^(e−n+1) − 1, which gives the bound.

## Lean

- `Erdos1016Lean/Bondy.lean`: the whole proof, about 250 lines, with only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- `Erdos1016.Bondy.bondy`: n − 1 ≤ 2^(e + 1 − n) for every pancyclic graph on `Fin n`.
- `Erdos1016.Bondy.lower`: the bound on h(n). It has exactly the type of
  `erdos_1016.variants.lower` in the formal statement of the problem in Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  ([PR #8422](https://github.com/google-deepmind/formal-conjectures/pull/8422)).

- `Challenge.lean`: the statement alone, with the definitions copied verbatim from
  formal-conjectures, so it can be audited without reading the proof. It imports only Mathlib.
- `Solution.lean`: the same statement, proved by the theorem above.
- `comparator.json` and `formalization.yaml`: metadata for the
  [Palomar](https://palomar-registry.org/) registry. `lake comparator` checks that
  `Solution.lean` proves exactly the statement in `Challenge.lean` using only the standard axioms.

Toolchain: Lean `v4.35.0-rc2` with Mathlib `v4.35.0-rc2`.

```bash
lake exe cache get
lake build
```

## References

- J. A. Bondy, *Pancyclic graphs I*, J. Combin. Theory Ser. B 11 (1971), 80–84.
- S. Griffin, *Minimal pancyclicity*, arXiv:1312.0274 (2013).
