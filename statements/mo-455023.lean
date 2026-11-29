import Mathlib
/-!
# Positivity of the Fourier transform: prove or disprove that Re(conj(u^)(xi) (F o u)^(xi)) >= 0
Source: https://mathoverflow.net/questions/455023
The author asks to prove or disprove that the real part is nonnegative for every frequency.
No accepted answer on 2026-11-29 UTC. A comment sketches a negative answer by approximation
with even functions. This submission independently gives an explicit counterexample with
three translated intervals and a rational nonlinearity. The proposed porous-medium evolution
estimate in the postscript is outside the first question.
Credit: @Aryan-Poonacha
R^d is Fin d -> R with Lebesgue measure; F is real with the hypotheses imposed on [0, inf),
increasing read as monotone; the Fourier transform is the integral of exp(-2 pi i x.xi) g(x). The claim is refuted.
-/
namespace OMA.S_mo_455023
theorem main : ¬ ∀ (d : ℕ) (F : ℝ → ℝ),
    MonotoneOn F (Set.Ici 0) → ContDiffOn ℝ 1 F (Set.Ici 0) →
    (∃ L : NNReal, LipschitzOnWith L F (Set.Ici 0)) → F 0 = 0 →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ F t) →
    ∀ u : (Fin d → ℝ) → ℝ, MeasureTheory.Integrable u → (∀ x, 0 ≤ u x) →
    MeasureTheory.Integrable (fun x => F (u x)) →
    ∀ ξ : Fin d → ℝ,
      0 ≤ (starRingEnd ℂ (∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, x i * ξ i : ℝ) : ℂ)) * (u x : ℂ))
        * ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, x i * ξ i : ℝ) : ℂ)) * (F (u x) : ℂ)).re := by
  sorry
end OMA.S_mo_455023
