import Mathlib

/-!
# Integral operator with Bessel kernel
Source: https://mathoverflow.net/questions/363550
Credit: @Aryan-Poonacha
Does this kernel give a bounded linear operator on $L^2(0,+\infty)$:
$$
 Af(x) =\int_{0}^\infty k(x,y) f(y) dy.
$$
Yes. I read the question, the unaccepted answer by Giorgio Metafune
(2020-06-19), and the displayed comments on 2026-11-29 UTC.
Metafune proved boundedness using a weighted kernel integral and the
Bessel decay estimate, and explained the change of variables in his
comment of 2020-06-20. Only the Lean formalization is this submission's
own. The later requests for a reference and terminology are omitted.
We use complex L² with Lebesgue measure on the positive half-line.
Cancelling the square root in the given Bessel series gives the kernel below at positive arguments.
-/
namespace OMA.S_mo_363550

open MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable def μ : Measure ℝ := volume.restrict (Set.Ioi 0)

noncomputable def kernel (s : ℝ) : ℝ :=
  ∑' m : ℕ, ((-1 : ℝ) ^ m * s ^ m) /
    ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))

theorem main :
    ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
        Integrable (fun y : ℝ => (kernel (x * y) : ℂ) * f y) μ ∧
          (A f) x = ∫ y, (kernel (x * y) : ℂ) * f y ∂μ := by
  sorry

end OMA.S_mo_363550
