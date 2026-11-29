import Mathlib

/-!
# Probability bound involving random, convex sets
Source: https://mathoverflow.net/questions/304640
Credit: @Aryan-Poonacha
Is there a family of sets $\mathcal{C}\subset\mathcal{B}(\mathbb{R}^d)$ (independent of $Z$) s.t. for each $t\in \mathbb{R}$,
\begin{align}
&|\mathsf{P}(X\in A_t\mid\mathcal{F})-\mathsf{P}(Y\in A_t\mid \mathcal{F})| \\
&\qquad\le \operatorname{esssup_{C\in\mathcal{C}}}|\mathsf{P}(X\in C\mid\mathcal{F})-\mathsf{P}(Y\in C\mid \mathcal{F})| \quad\text{a.s.}?
\end{align}
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
Left out: The second ask specifies the smaller family of deterministic closed halfspaces.
Conditional probabilities are conditional expectations of indicators. Comparison with the
essential supremum is expressed by testing every measurable almost-sure upper bound on the conditioning space.
-/
namespace OMA.S_mo_304640

open MeasureTheory
open scoped BigOperators MeasureTheory

noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (s : Set Ω) : Ω → ℝ :=
  μ[s.indicator (fun _ : Ω => (1 : ℝ)) | m]

theorem main : ∀ {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (d : ℕ) (X Y : Ω → Fin d → ℝ) (hX : Measurable X) (hY : Measurable Y),
    ∃ C : Set (Set (Fin d → ℝ)), (∀ B ∈ C, MeasurableSet B) ∧
      ∀ Z : Ω → Fin d → ℝ, @Measurable Ω (Fin d → ℝ) m inferInstance Z →
        ∀ (t : ℝ) (h : Ω → ℝ), @Measurable Ω ℝ m inferInstance h →
          (∀ B ∈ C, ∀ᵐ ω ∂μ,
            |condProb μ m (X ⁻¹' B) ω - condProb μ m (Y ⁻¹' B) ω| ≤ h ω) →
          ∀ᵐ ω ∂μ,
            |condProb μ m {w | (∑ j : Fin d, X w j * Z w j) ≤ t} ω -
             condProb μ m {w | (∑ j : Fin d, Y w j * Z w j) ≤ t} ω| ≤ h ω := by
  sorry

end OMA.S_mo_304640
