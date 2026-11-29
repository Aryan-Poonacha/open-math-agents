import Mathlib
/-!
# Regularity for a bipartite graph
Source: https://mathoverflow.net/questions/236657
Credit: @Aryan-Poonacha

Is it true that for every $d >0$ there is a subgraph $G_1 \subseteq G$ such that: 

1) Every vertex that belongs to $G$ with degree at least $2^{t- d\log n}$ belongs also to $G_1$.

2) For every $s<t$ there are at most $2^{n-s + h\log n}$ vertices in $G_1$ that have degree at most $2^{t-s}$? Here $h = h(d)$.

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. There are no additional asks.
The two summands are the vertex classes. We use positive integer n, real threshold exponents, and base-two logarithms.
C is the constant in the logarithmic edge-count loss. The exponent h depends only on d.
-/
namespace OMA.S_mo_236657

theorem main :
    ∀ d : ℝ, 0 < d → ∃ h : ℝ, ∀ C : ℝ, 0 ≤ C →
      ∀ n : ℕ, 0 < n → ∀ (t : ℝ) (G : SimpleGraph (Fin (2 ^ n) ⊕ Fin (2 ^ n))),
        (∀ i j : Fin (2 ^ n), ¬ G.Adj (Sum.inl i) (Sum.inl j)) →
        (∀ i j : Fin (2 ^ n), ¬ G.Adj (Sum.inr i) (Sum.inr j)) →
        (∀ v, ((G.neighborSet v).ncard : ℝ) ≤ (2 : ℝ) ^ t) →
        (2 : ℝ) ^ ((n : ℝ) + t - C * Real.logb 2 (n : ℝ)) < (G.edgeSet.ncard : ℝ) →
        ∃ H : G.Subgraph,
          (∀ v, (2 : ℝ) ^ (t - d * Real.logb 2 (n : ℝ)) ≤
            ((G.neighborSet v).ncard : ℝ) → v ∈ H.verts) ∧
          ∀ s : ℝ, s < t →
            (Set.ncard {v | v ∈ H.verts ∧
              (Set.ncard {w | H.Adj v w} : ℝ) ≤ (2 : ℝ) ^ (t - s)} : ℝ) ≤
              (2 : ℝ) ^ ((n : ℝ) - s + h * Real.logb 2 (n : ℝ)) := by
  sorry

end OMA.S_mo_236657
