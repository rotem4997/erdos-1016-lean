module

public import Erdos1016Lean

/-!
# Proof

Comparator checks that this declaration has exactly the statement of its counterpart in
`Challenge.lean`. The proof is `Erdos1016.Bondy.lower` in `Erdos1016Lean/Bondy.lean`.
-/

public section

/-- **Bondy's lower bound**: $h(n) \ge \log_2(n - 1) - 1$ for every $n \ge 3$. -/
theorem Erdos1016.erdos_1016.variants.lower (n : ℕ) (hn : 3 ≤ n) :
    Real.logb 2 (n - 1) - 1 ≤ Erdos1016.h n :=
  Erdos1016.Bondy.lower n hn
