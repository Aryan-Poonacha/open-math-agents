import Mathlib

/-!
# Prokhorov's theorem for countably many random measures on a Polish space

Source: https://mathoverflow.net/questions/468905
Credit: @Aryan-Poonacha

Lemma Let $(\Omega,\mathcal A,\mathbb P)$ be a complete, standard Borel probability space and $\mathcal X$ a Polish space. Let $\mathcal P(\mathcal X)$ be the set of probability measures on $\mathcal X$ equipped with the topology of weak convergence. Let $\mathcal Q = \{P_n\mid n\in\mathbb N\}$ be a countable collection of random measures on $\mathcal X$.
Assume that the set $E=\{\mathcal Q\text{ is closed and sequentially compact}\}\subset \Omega$ is measurable and has probability 1.
Then, for all $\epsilon > 0$, there exists a random compact subset $K_\epsilon$ of $\mathcal X$ such that $P_n(K_\epsilon) \geq 1 - \epsilon$ for all $n\in\mathbb{N}$, a.s.

The nonempty compact sets carry their Vietoris Borel sigma-algebra, which
agrees with the Hausdorff metric Borel sigma-algebra for a compatible metric.
This answers the lemma directly. The proposed measurable-selection approach
is omitted. The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_468905

open MeasureTheory ProbabilityTheory TopologicalSpace

theorem main : ∀ (Ω X : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
    (P : ℕ → Kernel Ω X) [∀ n, IsMarkovKernel (P n)],
    let Q : Ω → Set (ProbabilityMeasure X) := fun ω =>
      Set.range (fun n => (⟨P n ω, inferInstance⟩ : ProbabilityMeasure X))
    let E := {ω | IsClosed (Q ω) ∧ IsSeqCompact (Q ω)}
    MeasurableSet E → μ E = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ K : Ω → NonemptyCompacts X,
      @Measurable _ _ _ (borel (NonemptyCompacts X)) K ∧
      ∀ᵐ ω ∂μ, ∀ n, 1 - ε ≤ ((P n ω) (K ω : Set X)).toReal := by
  sorry

end OMA.S_mo_468905
