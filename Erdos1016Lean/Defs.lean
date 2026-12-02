module

public import Mathlib

/-!
# Definitions

Verbatim copies of the definitions in `Challenge.lean`, which in turn are copied from
Google DeepMind's formal-conjectures repository (`FormalConjectures/ErdosProblems/1016.lean`).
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
