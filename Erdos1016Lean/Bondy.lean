/-
Copyright 2026 Rotem Ashkenazi.
Licensed under the Apache License, Version 2.0.
-/
import FormalConjectures.ErdosProblems.«1016»

/-!
# Bondy's lower bound for pancyclic graphs (Erdős Problem 1016)

A graph on $n$ vertices is pancyclic if it has a cycle of every length $3, \ldots, n$. Let
$n + h(n)$ be the least number of edges of a pancyclic graph on $n$ vertices. Bondy (1971)
stated without proof that $h(n) \ge \log_2(n - 1) - 1$. This file proves it.

The definitions `Erdos1016.IsPancyclic`, `Erdos1016.m` and `Erdos1016.h` come from
`FormalConjectures/ErdosProblems/1016.lean` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures). The main theorem
`Erdos1016.Bondy.lower` has exactly the type of `erdos_1016.variants.lower` there.

## Proof

Let $G$ be pancyclic with $e$ edges. Take a Hamiltonian cycle $v_0 v_1 \cdots v_{n-1} v_0$ and let
$P$ be the path $v_0 v_1 \cdots v_{n-1}$, with $n - 1$ edges. Let $X$ be the remaining
$e - n + 1$ edges.

* The edge set of a cycle is *even*: every vertex meets $0$ or $2$ of its edges.
* The symmetric difference of two even sets is even.
* An even set contained in the path $P$ is empty: going along the path, the first vertex meets at
  most one edge of the set, so none, and so on (`eq_empty_of_subset_path`).
* So two cycles that use the same edges of $X$ have the same edge set.
* Cycles of the $n - 2$ lengths $3, \ldots, n$ have different edge sets. They use $n - 2$
  different nonempty subsets of $X$. Hence $n - 2 \le 2^{e - n + 1} - 1$ (`bondy`).

## References

* J. A. Bondy, *Pancyclic graphs I*, J. Combin. Theory Ser. B 11 (1971), 80–84.
* S. Griffin, *Minimal pancyclicity*, arXiv:1312.0274 (2013).
-/

namespace Erdos1016.Bondy

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The number of edges of `S` incident to `v`. -/
def deg (S : Finset (Sym2 V)) (v : V) : ℕ := (S.filter (v ∈ ·)).card

/-- Every vertex is incident to an even number of edges of `S`. -/
def IsEven (S : Finset (Sym2 V)) : Prop := ∀ v, Even (deg S v)

theorem isEven_empty : IsEven (∅ : Finset (Sym2 V)) := fun v => by simp [deg]

theorem IsEven.symmDiff {S T : Finset (Sym2 V)} (hS : IsEven S) (hT : IsEven T) :
    IsEven (symmDiff S T) := by
  intro v
  have h1 := hS v
  have h2 := hT v
  unfold deg at *
  have hf : (_root_.symmDiff S T).filter (v ∈ ·) =
      _root_.symmDiff (S.filter (v ∈ ·)) (T.filter (v ∈ ·)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hf, symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have e1 := Finset.card_sdiff_add_card_inter (S.filter (v ∈ ·)) (T.filter (v ∈ ·))
  have e2 := Finset.card_sdiff_add_card_inter (T.filter (v ∈ ·)) (S.filter (v ∈ ·))
  rw [Finset.inter_comm] at e2
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨a + b - (S.filter (v ∈ ·) ∩ T.filter (v ∈ ·)).card, ?_⟩
  omega

/-- The edges of a cycle form an even set. -/
theorem isEven_edges {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    IsEven p.edges.toFinset := by
  intro v
  have h := (hp.isTrail.even_countP_edges_iff v).2 (fun h => absurd rfl h)
  unfold deg
  have hset : p.edges.toFinset.filter (v ∈ ·) = (p.edges.filter (fun e => decide (v ∈ e))).toFinset := by
    ext e; simp
  rw [hset, List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _),
    ← List.countP_eq_length_filter]
  exact h

/-- Along a sequence `f 0, …, f k` that is injective on `[0, k]`, the only even set of path edges
`s(f i, f (i + 1))` is the empty set. -/
theorem eq_empty_of_subset_path (f : ℕ → V) (k : ℕ) (hf : Set.InjOn f (Set.Iic k))
    (D : Finset (Sym2 V)) (hD : D ⊆ (range k).image (fun i => s(f i, f (i + 1))))
    (heven : IsEven D) : D = ∅ := by
  have key : ∀ i, i < k → s(f i, f (i + 1)) ∉ D := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hmem
      have hsub : D.filter (f i ∈ ·) ⊆ {s(f i, f (i + 1))} := by
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨heD, hfe⟩ := he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hD heD)
        rw [Finset.mem_range] at hj
        rw [Finset.mem_singleton]
        rcases Sym2.mem_iff.1 hfe with h | h
        · have := hf (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h
          subst this; rfl
        · have := hf (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h
          exact absurd heD (ih j (by omega) hj)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      obtain ⟨c, hc⟩ := heven (f i)
      unfold deg at hc
      have h0 : (D.filter (f i ∈ ·)).card = 0 := by omega
      rw [Finset.card_eq_zero] at h0
      have : s(f i, f (i + 1)) ∈ D.filter (f i ∈ ·) :=
        Finset.mem_filter.2 ⟨hmem, Sym2.mem_mk_left _ _⟩
      simp [h0] at this
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hD he)
  exact key j (Finset.mem_range.1 hj) he

omit [DecidableEq V] in
/-- Consecutive vertices of a walk span an edge of the walk. -/
theorem mk_getVert_mem_edges {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {i : ℕ}
    (hi : i < p.length) : s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h q ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Walk.length_cons] at hi
      simp only [Walk.getVert_cons_succ, Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih (by omega))

/-- **Bondy's lower bound** (stated in 1971, proved by Griffin 2013): a pancyclic graph on `n`
vertices with `e` edges satisfies `n - 1 ≤ 2 ^ (e + 1 - n)`. -/
theorem bondy {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsPancyclic G) : n - 1 ≤ 2 ^ (G.edgeFinset.card + 1 - n) := by
  classical
  obtain ⟨u, p, hp, hlen⟩ := hG n hn (by simp)
  set f := p.getVert with hf_def
  set P := (range (n - 1)).image (fun i => s(f i, f (i + 1))) with hP_def
  set E := G.edgeFinset with hE_def
  set X := E \ P with hX_def
  have hinj : Set.InjOn f (Set.Iic (n - 1)) := by
    intro a ha b hb hab
    exact hp.getVert_injOn' (by simpa [hlen] using ha) (by simpa [hlen] using hb) hab
  have hPE : P ⊆ E := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    rw [mem_range] at hi
    rw [hE_def, SimpleGraph.mem_edgeFinset]
    exact p.edges_subset_edgeSet (mk_getVert_mem_edges p (by omega))
  have hPcard : P.card = n - 1 := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h1
    · have a := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h1
      have b := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h2
      omega
  have key : ∀ S T : Finset (Sym2 (Fin n)), S ⊆ E → T ⊆ E → IsEven S → IsEven T →
      S ∩ X = T ∩ X → S = T := by
    intro S T hS hT heS heT hX
    have hD := eq_empty_of_subset_path f (n - 1) hinj (_root_.symmDiff S T) ?_
      (heS.symmDiff heT)
    · exact symmDiff_eq_bot.1 hD
    · intro e he
      by_contra hPe
      have heE : e ∈ E := by
        rcases Finset.mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
        · exact hS h
        · exact hT h
      have heX : e ∈ X := mem_sdiff.2 ⟨heE, hPe⟩
      have h' : e ∈ S ∩ X ↔ e ∈ T ∩ X := by rw [hX]
      simp only [mem_inter, heX, and_true] at h'
      rcases Finset.mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (h'.1 h1)
      · exact h2 (h'.2 h1)
  have hcyc : ∀ k ∈ Icc 3 n, ∃ S : Finset (Sym2 (Fin n)), S ⊆ E ∧ IsEven S ∧ S.card = k := by
    intro k hk
    rw [mem_Icc] at hk
    obtain ⟨v, c, hc, hck⟩ := hG k hk.1 (by simpa using hk.2)
    refine ⟨c.edges.toFinset, ?_, isEven_edges hc, ?_⟩
    · intro e he
      rw [List.mem_toFinset] at he
      exact SimpleGraph.mem_edgeFinset.2 (c.edges_subset_edgeSet he)
    · rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges, hck]
  choose! S hSE hSeven hScard using hcyc
  have hmaps : ∀ k ∈ Icc 3 n, S k ∩ X ∈ X.powerset.erase ∅ := by
    intro k hk
    refine mem_erase.2 ⟨?_, mem_powerset.2 inter_subset_right⟩
    intro h0
    have h1 := key (S k) ∅ (hSE k hk) (empty_subset _) (hSeven k hk) isEven_empty
      (by rw [h0]; simp)
    have h3 := hScard k hk
    rw [h1, card_empty] at h3
    rw [mem_Icc] at hk
    omega
  have hinj2 : Set.InjOn (fun k => S k ∩ X) (Icc 3 n : Set ℕ) := by
    intro a ha b hb hab
    rw [mem_coe] at ha hb
    have h1 := key (S a) (S b) (hSE a ha) (hSE b hb) (hSeven a ha) (hSeven b hb) hab
    rw [← hScard a ha, ← hScard b hb, h1]
  have hcount := card_le_card_of_injOn _ hmaps hinj2
  rw [Nat.card_Icc, card_erase_of_mem (empty_mem_powerset X), card_powerset] at hcount
  have hXcard : X.card = E.card - (n - 1) := by
    rw [hX_def, card_sdiff_of_subset hPE, hPcard]
  have hEn : n - 1 ≤ E.card := hPcard ▸ card_le_card hPE
  rw [hXcard, show E.card - (n - 1) = E.card + 1 - n by omega] at hcount
  have := Nat.one_le_two_pow (n := E.card + 1 - n)
  omega

/-- The complete graph is pancyclic. -/
theorem isPancyclic_top (n : ℕ) : IsPancyclic (⊤ : SimpleGraph (Fin n)) := by
  intro k hk hkn
  rw [← cycleGraph_isContained_iff (by omega)]
  exact isContained_top_iff.2 ⟨Fin.castLEEmb (by simpa using hkn)⟩

/-- The statement `erdos_1016.variants.lower`: $h(n) \ge \log_2(n - 1) - 1$ for $n \ge 3$. -/
theorem lower (n : ℕ) (hn : 3 ≤ n) : Real.logb 2 (n - 1) - 1 ≤ h n := by
  classical
  have hne : {e | ∃ G : SimpleGraph (Fin n), IsPancyclic G ∧ G.edgeSet.ncard = e}.Nonempty :=
    ⟨_, ⊤, isPancyclic_top n, rfl⟩
  obtain ⟨G, hG, hGe⟩ := Nat.sInf_mem hne
  have hm : G.edgeFinset.card = m n := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact hGe
  have hb := bondy hn G hG
  rw [hm] at hb
  have hk1 : 1 ≤ m n + 1 - n := by
    by_contra hk
    rw [show m n + 1 - n = 0 by omega, pow_zero] at hb
    omega
  have hreal : ((n : ℝ) - 1) ≤ (2 : ℝ) ^ (m n + 1 - n) := by
    have : ((n - 1 : ℕ) : ℝ) ≤ ((2 ^ (m n + 1 - n) : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at this
    exact this
  have hlog : Real.logb 2 ((n : ℝ) - 1) ≤ ((m n + 1 - n : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith), Real.rpow_natCast]
    exact hreal
  have hcast : ((m n + 1 - n : ℕ) : ℝ) = (m n : ℝ) + 1 - n := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold h
  push_cast
  linarith

/-- The statement matches `erdos_1016.variants.lower` in formal-conjectures. -/
example : type_of% @erdos_1016.variants.lower := @lower

end Erdos1016.Bondy
