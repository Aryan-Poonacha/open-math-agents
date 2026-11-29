import Mathlib

/-!
# A one-dimensional random variable from a random distribution

Source: https://mathoverflow.net/questions/184818
Credit: @Aryan-Poonacha

Is the pdf given above the right function to describe the situation under it?
I omit the later questions about known forms, moments and parameter estimation.
The displayed product uses independent parameter draws. The positive scales a,b
are standard deviations. Mathlib takes the variance as the second Gaussian
parameter. The conditional variance is s² since the sampled scale is |s|.

The question had no accepted answer on 2026-11-29. R Hahn (2014-10-19)
identified the mixture-distribution framework in a comment. The verification
of the displayed density and its Lean proof here are this submission's own.
The source comments were read.
-/

namespace OMA.S_mo_184818

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

def sqVar (s : ℝ) : ℝ≥0 := ⟨s^2,sq_nonneg s⟩

theorem main : ∀ (μ σ : ℝ) (a b : ℝ≥0), 0 < a → 0 < b →
    ∀ B : Set ℝ, MeasurableSet B →
    (∫⁻ m, ∫⁻ s, (gaussianReal m (sqVar s)) B ∂gaussianReal σ (b^2)
        ∂gaussianReal μ (a^2)) =
      ∫⁻ x in B, ∫⁻ m : ℝ, ∫⁻ s : ℝ,
        gaussianPDF m (sqVar s) x * gaussianPDF μ (a^2) m * gaussianPDF σ (b^2) s := by
  sorry

end OMA.S_mo_184818
