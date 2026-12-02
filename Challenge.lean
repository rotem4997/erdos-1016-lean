module

public import Mathlib

/-!
# Bondy's lower bound for pancyclic graphs (Erdős Problem 1016) — statement

A graph on $n$ vertices is pancyclic if it has a cycle of every length $3, \ldots, n$. Let
$n + h(n)$ be the least number of edges of a pancyclic graph on $n$ vertices. Bondy (1971)
stated, and Griffin (2013) proved, that $h(n) \ge \log_2(n - 1) - 1$ for $n \ge 3$.

The definitions below are copied verbatim from Google DeepMind's formal-conjectures repository
(`FormalConjectures/ErdosProblems/1016.lean`), and the theorem has the same name and statement as
`Erdos1016.erdos_1016.variants.lower` there.

*References:* J. A. Bondy, *Pancyclic graphs I*, J. Combin. Theory Ser. B **11** (1971), 80–84;
S. Griffin, *Minimal pancyclicity*, [arXiv:1312.0274](https://arxiv.org/abs/1312.0274) (2013).
-/

@[expose] public section

open Filter

namespace Erdos1016

/-- A graph on a finite vertex type is pancyclic if it contains a cycle of length $k$ for every
$3 \le k \le \lvert V\rvert$. -/
def IsPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ k, 3 ≤ k → k ≤ Fintype.card V → ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k

/-- The minimum number of edges of a pancyclic graph on $n$ vertices. -/
noncomputable def m (n : ℕ) : ℕ :=
  sInf {e | ∃ G : SimpleGraph (Fin n), IsPancyclic G ∧ G.edgeSet.ncard = e}

/-- $h(n) = m(n) - n$: a pancyclic graph on $n$ vertices has $n + h(n)$ edges at the minimum. -/
noncomputable def h (n : ℕ) : ℤ := (m n : ℤ) - n

end Erdos1016

/-- **Bondy's lower bound**: $h(n) \ge \log_2(n - 1) - 1$ for every $n \ge 3$. -/
theorem Erdos1016.erdos_1016.variants.lower (n : ℕ) (hn : 3 ≤ n) :
    Real.logb 2 (n - 1) - 1 ≤ Erdos1016.h n := by
  sorry
