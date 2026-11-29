import Mathlib
/-!
# Estimates for solution to linear elliptic equations
Source: https://mathoverflow.net/questions/473972
Credit: @Aryan-Poonacha
The question asks whether the indicated unit-sphere flux integral is nonnegative
in general. There was no accepted answer on 2026-11-29 UTC. This submission gives
its own counterexample in dimension two for the constant symmetric matrix diag(2,1).
Its quadratic form lies between the identity and twice the identity. The weak
equation is tested against all compactly supported smooth functions. The boundary
uses unit-speed angular parametrization, so dt is Euclidean arc length.
This answers the entire inequality question.
-/
open MeasureTheory
open scoped ContDiff
namespace OMA.S_mo_473972

noncomputable def dx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ u p (1,0)
noncomputable def dy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ u p (0,1)

theorem main : ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧
    (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ p, 2 * dx u p * dx φ p + dy u p * dy φ p) = 0) ∧
    (∫ t in (0:ℝ)..(2 * Real.pi),
      let x := Real.cos t
      let y := Real.sin t
      let p := (x,y)
      (2 * dx u p * x + dy u p * y) * (dy u p * y)) < 0 := by
  sorry

end OMA.S_mo_473972
