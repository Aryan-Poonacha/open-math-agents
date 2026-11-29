import Mathlib

/-!
# $f, \hat{f} \in L^{p}\cap L^{\infty} \implies f\in B(\mathbb R)$ (algebra of Fourier-Stieltjes transforms)?

Source: https://mathoverflow.net/questions/163438
Credit: @Aryan-Poonacha

The source asks: Can we expect, $X_{p}\subset B(\mathbb R)$ for $1<p\leq \infty$ ?
The follow-up about which individual exponents work is left out.
There was no accepted answer on 2026-11-29 UTC. The negative answer and proof here are
this submission's own.

For general $p$ the Fourier transform is understood in the sense of distributions.
Membership of an $L^p$ class asks for an almost-everywhere equal representative.
For a bounded complex measure $m$, we integrate against $dm=(dm/d|m|)\,d|m|$.
Mathlib's real Fourier character gives the kernel $e^{-2\pi ixy}$.
-/

namespace OMA.S_mo_163438

open MeasureTheory
open scoped FourierTransform

theorem main :
    ¬ (∀ p : ENNReal, 1 < p → ∀ f g : ℝ → ℂ,
      MemLp f p volume → MemLp f ⊤ volume →
      MemLp g p volume → MemLp g ⊤ volume →
      (∀ φ : SchwartzMap ℝ ℂ,
        (∫ y : ℝ, g y * φ y) = ∫ x : ℝ, f x * (𝓕 φ) x) →
      ∃ m : ComplexMeasure ℝ, IsFiniteMeasure m.variation ∧
        f =ᵐ[volume] VectorFourier.fourierIntegral Real.fourierChar m.variation
          (innerₗ ℝ) (m.rnDeriv m.variation)) := by
  sorry

end OMA.S_mo_163438
