import Mathlib

/-!
# If the operators satisfy an inequality, does their sum satisfy the same inequality?

Source: https://mathoverflow.net/questions/462606
Credit: @Aryan-Poonacha

Again, I am trying to prove that if Bᵢ′ satisfy the above inequality, then
(B₁′ + ⋯ + Bₙ′) also satisfies this inequality. No further ask is omitted.
The question had no accepted answer on 2026-11-29 UTC. The answer and proof
are this submission's own. Bool labels the two equiprobable signs. The common
uniform weight cancels on the two sides. As usual the real logarithm in the
integrand is taken on the absolute value, with zero contribution where f vanishes.
Each summand acts on the indicated coordinate of the product.
-/
namespace OMA.S_mo_462606

noncomputable def rms {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  Real.sqrt ((∑ x, (f x)^2) / (Fintype.card α : ℝ))

def satisfies {α : Type} [Fintype α] (B : (α → ℝ) → α → ℝ) : Prop :=
  ∀ f : α → ℝ,
    (∑ x, (f x)^2 * (Real.log (|f x| / rms f))^2) ≤ ∑ x, B f x * f x

theorem main : ∀ (n : ℕ), 0 < n →
    ∀ B : Fin n → ((Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)),
      (∀ i, satisfies (fun f => B i f)) →
      satisfies (α := Fin n → Bool) (fun f x =>
        ∑ i : Fin n, B i (fun b => f (Function.update x i b)) (x i)) := by
  sorry

end OMA.S_mo_462606
