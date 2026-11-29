import Mathlib

/-!
# On the decay of a supersolution of a Sturm Liouville eigenvalue problem

Source: https://mathoverflow.net/questions/459942
Credit: @Aryan-Poonacha

does there exist a supersolution $u\in C^2(\mathbb{R})$ of \eqref{Eq 1} such that there exists $C>0$ satisfying
$$ \frac 1C u(x) \leq \frac{1}{x^2+1} \leq C u(x), \forall x \in \mathbb{R}. $$
For the displayed elliptic operator with positive leading coefficient, a classical supersolution satisfies L u ≤ 0. The distributional variant and request for references are omitted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_459942

theorem main :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x : ℝ, (1 + x ^ 2) * deriv (deriv u) x + 3 * x * deriv u x + u x ≤ 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
        (1 / C) * u x ≤ 1 / (x ^ 2 + 1) ∧ 1 / (x ^ 2 + 1) ≤ C * u x) := by
  sorry

end OMA.S_mo_459942
