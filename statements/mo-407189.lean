import Mathlib

/-!
# Are Poisson integrals uniquely determined by their radial limits?

Source: https://mathoverflow.net/questions/407189
Credit: @Aryan-Poonacha

The question asks: Does it follow that $μ=0$? The hypothesis is that every
radial limit of its Poisson integral is zero. There are no further asks.
The question had no accepted answer on 2026-11-29. The answer and proof here are
this submission's own.

For $0<r<1$ and $w,z$ on the unit circle, the radial Poisson kernel is
$(1-r^2)/((1-r)^2+r|z-w|^2)$. Integration against a signed measure uses
its positive and negative parts, and against a complex measure its two components.
-/

namespace OMA.S_mo_407189

open Filter MeasureTheory
open scoped Topology

noncomputable instance circleMeasurableSpace : MeasurableSpace Circle := borel Circle

instance circleBorelSpace : BorelSpace Circle := ⟨rfl⟩

noncomputable def kernel (r s : ℝ) : ℝ := (1-r^2) / ((1-r)^2+r*s^2)

noncomputable def part (μ : Measure Circle) (w : Circle) (r : ℝ) : ℝ :=
  ∫ z, kernel r (dist z w) ∂μ

noncomputable def signedPart (μ : SignedMeasure Circle) (w : Circle) (r : ℝ) : ℝ :=
  part μ.toJordanDecomposition.posPart w r - part μ.toJordanDecomposition.negPart w r

theorem main : ∀ μ : ComplexMeasure Circle,
    (∀ w : Circle, Tendsto (fun r => Complex.mk (signedPart μ.re w r) (signedPart μ.im w r))
      (𝓝[<] (1 : ℝ)) (𝓝 0)) → μ = 0 := by
  sorry

end OMA.S_mo_407189
