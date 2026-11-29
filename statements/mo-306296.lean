import Mathlib

/-!
# Probability of an n-sphere cap w.r.t. to the Angular Central Gaussian Distribution

Source: https://mathoverflow.net/questions/306296
Credit: @Aryan-Poonacha

Is the probability that X/‖X‖ lies at distance less than b from q at most
the probability of the same cap about the first coordinate vector?
There are no omitted asks. There was no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.

A standard Gaussian vector z is scaled in coordinate i by √(d i), so X has
law N(0,D). Index zero denotes the first coordinate. The event is restricted
to X ≠ 0, where normalization is defined; the excluded point has Gaussian
probability zero since all variances are positive.
-/

namespace OMA.S_mo_306296

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def scale {n : ℕ} (d : Fin n → ℝ) (z : E n) : E n :=
  WithLp.toLp 2 (fun i => Real.sqrt (d i) * z i)

def cap {n : ℕ} (d : Fin n → ℝ) (q : E n) (b : ℝ) : Set (E n) :=
  {z | scale d z ≠ 0 ∧ ‖‖scale d z‖⁻¹ • scale d z - q‖ < b}

theorem main : ∀ (m : ℕ) (d : Fin (m+1) → ℝ) (hd : Antitone d)
    (hp : ∀ i, 0 < d i) (q : E (m+1)) (hq : ‖q‖ = 1)
    (b : ℝ) (hb : 0 < b) (hb' : b < Real.sqrt 2),
    stdGaussian (E (m+1)) (cap d q b) ≤
      stdGaussian (E (m+1)) (cap d (EuclideanSpace.single 0 (1:ℝ)) b) := by
  sorry

end OMA.S_mo_306296
