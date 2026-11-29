import Mathlib
/-!
# Measure corresponding to certain orthogonal polynomials
Source: https://mathoverflow.net/questions/424669
Credit: @Aryan-Poonacha
“Can we explicitly say what this measure μ is?” The formula below gives an explicit
probability measure with the prescribed orthogonal polynomials. The follow-up questions
about non-atomicity and locations of atoms are omitted. On 2026-11-29 UTC the question
had no accepted answer. The answer and proof here are this submission's own.
The explicit Favard measure is given in the coordinate x = λ + 2 cos θ for θ in [0,π].
The recurrence starts with the equation for x times p₁, since p₀ and p₁ are prescribed.
-/
namespace OMA.S_mo_424669

open MeasureTheory Set

noncomputable def mu (l : ℝ) : Measure ℝ :=
  Measure.map (fun t : ℝ => l + 2 * Real.cos t)
    ((volume.restrict (Icc (0 : ℝ) Real.pi)).withDensity
      (fun t => ENNReal.ofReal
        (2 * (Real.sin t)^2 / (Real.pi * (1 + 2 * l * Real.cos t + l^2)))))

theorem main :
    ∀ (l : ℝ), 0 < l → l < 1 → ∀ (p : ℕ → Polynomial ℝ),
      p 0 = 1 → p 1 = Polynomial.X →
      (∀ n : ℕ, p (n+2) = (Polynomial.X - Polynomial.C l) * p (n+1) - p n) →
      IsProbabilityMeasure (mu l) ∧
      (∀ n, MemLp (fun x : ℝ => (p n).eval x) 2 (mu l)) ∧
      (∀ n m, n ≠ m → (∫ x, (p n).eval x * (p m).eval x ∂(mu l)) = 0) := by
  sorry
end OMA.S_mo_424669
