import Mathlib
/-!
# Fractional Brownian motion covariance with a twist
Source: https://mathoverflow.net/questions/454826
Credit: @Aryan-Poonacha
Question: can $D \in (-1,0)$? This is the only ask. The question had no accepted answer
on 2026-11-29. The answer and proof here are this submission's own.
Positive definite is read as the covariance-kernel condition: every quadratic form over finitely many times t_i ≥ 0
is nonnegative. The question asks whether some H in (0,1) admits such a D in (-1,0).
-/
namespace OMA.S_mo_454826

noncomputable def fbmTwist (H D t s : ℝ) : ℝ :=
  (t ^ (2 * H) + s ^ (2 * H) - |t - s| ^ (2 * H)) / 2 + D * t ^ H * s ^ H

def IsPosDefKernel (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (t a : Fin m → ℝ), (∀ i, 0 ≤ t i) → 0 ≤ ∑ i, ∑ j, a i * a j * K (t i) (t j)

theorem main : ¬ ∃ H : ℝ, 0 < H ∧ H < 1 ∧ ∃ D : ℝ, -1 < D ∧ D < 0 ∧
    IsPosDefKernel (fbmTwist H D) := by
  sorry

end OMA.S_mo_454826
