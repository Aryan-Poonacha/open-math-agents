import Mathlib

/-!
# Epidemic modelling: expectation of time of infection given the distribution of transmission and recovery
Source: https://mathoverflow.net/questions/432348
Credit: @Aryan-Poonacha
Can I express the expected value of
\begin{equation}
\langle \tau\rangle_\text{total}=\int_0^\infty \tau \psi_\text{inf}(\tau)\Psi_\text{rec}(\tau)\mathrm{d}\tau
\end{equation}
in terms of the moment(s) of the two other distributions $\psi_\text{inf},\psi_\text{rec}$ where $\Psi_\text{rec}(\tau)$ is the survival function of the recover distribution.
Left out: The second ask about I, the integral without the factor τ.
Time is positive. A density f for log-time x corresponds to time density f(log t)/t, and conversely f(x) = exp(x) ψ(exp x). Thus the kth raw moment weights f by exp(x)^k and survival at exp(x) integrates g above x. Even when all raw moments are finite the first integral is not determined.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
-/
namespace OMA.S_mo_432348

open MeasureTheory Set
def density (f : ℝ → ℝ) : Prop :=
  (∀ᵐ x, 0 ≤ f x) ∧ (∫ x, f x) = 1 ∧
  ∀ k : ℕ, Integrable (fun x => Real.exp x ^ k * f x)

noncomputable def moments (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x, Real.exp x ^ k * f x

noncomputable def total (f g : ℝ → ℝ) : ℝ :=
  ∫ x, Real.exp x * f x * (∫ y in Ioi x, g y)

theorem main : ¬ ∃ F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ,
    ∀ f g : ℝ → ℝ, density f → density g → total f g = F (moments f) (moments g) := by
  sorry
end OMA.S_mo_432348
