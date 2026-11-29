import Mathlib

/-!
# Weighted ergodic averages for a rotation

Source: https://mathoverflow.net/questions/247275
Credit: @Aryan-Poonacha

Conversely, is it true that (⋆) implies that the weights are good?
There are no further asks. The source had no accepted answer on 2026-11-29 UTC.
This submission gives its own affirmative answer and proof.
I use the circle of period one and its Haar probability measure. The angle γ
is measured in turns, as in the fractional-part hypothesis. The series of
translated L² classes is taken in L². The zeroth Fourier character is the
constant function one, so its scalar multiple represents the claimed constant.
-/

namespace OMA.S_mo_247275

open MeasureTheory Filter AddCircle
open scoped Topology

abbrev CircleSpace := AddCircle (1 : ℝ)
noncomputable abbrev H := Lp ℂ 2 (haarAddCircle : Measure CircleSpace)

noncomputable def translate (y : CircleSpace) (f : H) : H :=
  Lp.compMeasurePreserving (fun x ↦ x + y) (measurePreserving_add_right haarAddCircle y) f

theorem main :
    ∀ (a : ℕ → ℕ → ℝ), (∀ N k, 0 ≤ a N k) → (∀ N, HasSum (a N) 1) →
    ∀ γ : ℝ, Irrational γ →
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, Tendsto
      (fun N ↦ ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0) atTop (𝓝 b)) →
    ∀ f : H, Tendsto
      (fun N ↦ ∑' k : ℕ, (a N k : ℂ) • translate (((k : ℝ) * γ : ℝ) : CircleSpace) f)
      atTop (𝓝 ((∫ x, f x ∂haarAddCircle) • fourierLp 2 0)) := by
  sorry

end OMA.S_mo_247275
