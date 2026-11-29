import Mathlib

/-!
# Marginalizing multivariate normal over defined interval

Source: https://mathoverflow.net/questions/133780
Credit: @Aryan-Poonacha

Ask: I am trying to obtain an analytic expression for the following Gaussian integral

$$\frac{1}{\sqrt{(2 \pi)^n |\Sigma|}} \int \kern-0.2em \cdots \kern-0.2em \int d\mathbf{x}_{\sim i} \; e^{-\frac{1}{2} \mathbf{x}^T \Sigma^{-1} \mathbf{x} } \; \theta (\mathbf{\alpha} \cdot \mathbf{x}) $$
The answer is the remaining marginal density times the normal CDF in the
nondegenerate case, with a strict indicator when the other weighted coordinates
have zero variance. The strict inequality is specified in the question.
I read the question and its displayed comment on 2026-11-29 UTC. No answer was
accepted. The formula and argument are this submission’s own. The supplementary
request for intuition or references is omitted.
-/

namespace OMA.S_mo_133780

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem main : ∀ (n : ℕ) (i : Fin n) (a : Fin n → ℝ)
    (v : Fin n → ℝ≥0), (∀ j, 0 < v j) → ∀ t : ℝ,
    let J := {j : Fin n // j ≠ i}
    let w : ℝ := ∑ j : J, (a j.1) ^ 2 * (v j.1 : ℝ)
    (∫ z : J → ℝ,
      if 0 < a i * t + (∑ j : J, a j.1 * z j) then
        gaussianPDFReal 0 (v i) t * (∏ j : J, gaussianPDFReal 0 (v j.1) (z j))
      else 0) =
      gaussianPDFReal 0 (v i) t *
        (if w = 0 then (if 0 < a i * t then 1 else 0)
         else ∫ x in Set.Iic (a i * t / Real.sqrt w), gaussianPDFReal 0 1 x) := by
  sorry

end OMA.S_mo_133780
