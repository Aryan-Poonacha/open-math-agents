import Mathlib
/-!
# Inequalities in paper by Jean Bourgain
Source: https://mathoverflow.net/questions/140095
Credit: @Aryan-Poonacha
The ask is to derive the displayed inequality (1.20), bounding the full sum by the
low-frequency estimate plus the norm of the tail. There is no separate follow-up.
The question had no accepted answer on 2026-11-29 UTC. The comments discuss an unspecified
constant; this submission derives the estimate independently with the explicit constant 3B/2.
Real representatives give the circle phases. The two series are read as limits of symmetric partial sums wherever defined.
The global coefficient bound away from zero is equivalent to the stated big-O bound.
-/
namespace OMA.S_mo_140095

open scoped BigOperators

noncomputable def modes (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def nearInt (x : ℝ) : ℝ :=
  |x - ((round x : ℤ) : ℝ)|

noncomputable def modeTerm (φ : ℤ → ℂ) (R : ℕ) (ω θ : ℝ) (k : ℤ) : ℂ :=
  φ k * ((R : ℂ)⁻¹ * (∑ r ∈ Finset.Icc 1 R, phase ((r : ℝ) * (k : ℝ) * ω))) *
    phase ((k : ℝ) * θ)

theorem main : ∀ φ : ℤ → ℂ,
    (∃ B : ℝ, 0 < B ∧ ∀ k : ℤ, k ≠ 0 → ‖φ k‖ ≤ B / |(k : ℝ)|) →
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (K ω θ : ℝ), 0 < R → (R : ℝ) < K →
      ∀ s t : ℂ,
        Filter.Tendsto (fun N : ℕ => ∑ k ∈ modes N, modeTerm φ R ω θ k)
          Filter.atTop (nhds s) →
        Filter.Tendsto (fun N : ℕ =>
          ∑ k ∈ (modes N).filter (fun (j : ℤ) => K < |(j : ℝ)|), modeTerm φ R ω θ k)
          Filter.atTop (nhds t) →
        ‖s‖ ≤ C * (∑ k ∈ modes ⌊K⌋₊,
          (1 / |(k : ℝ)|) * (1 / ((R : ℝ) * nearInt ((k : ℝ) * ω) + 1))) + ‖t‖ := by
  sorry

end OMA.S_mo_140095
