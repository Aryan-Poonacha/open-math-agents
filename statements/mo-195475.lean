import Mathlib

/-!
# Linear forms with best approximation vectors lying in a subspace
Source: https://mathoverflow.net/questions/195475
Credit: @Aryan-Poonacha
Can all the best approximation vectors lie in H if the vector m is irrational in the
sense that the family 1, m₁, …, mₙ is linearly independent over ℚ?
I omit the subsequent ask about non-singular coefficients.
No accepted answer on 2026-11-29 UTC. The affirmative argument here is my own.
The possibility question ranges over positive dimensions. Squared Euclidean length gives the same ordering as length.
Error is distance to the embedded integers, and ties count as best approximations.
-/
namespace OMA.S_mo_195475

open scoped BigOperators

def lengthSq {n : ℕ} (u : Fin n → ℤ) : ℤ :=
  ∑ i, (u i) ^ 2

noncomputable def approximationError {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℤ) : ℝ :=
  Metric.infDist (∑ i, m i * (u i : ℝ)) (Set.range (fun k : ℤ => (k : ℝ)))

def IsBest {n : ℕ} (m : Fin n → ℝ) (u : Fin n → ℤ) : Prop :=
  u ≠ 0 ∧ ∀ v : Fin n → ℤ, v ≠ 0 → lengthSq v ≤ lengthSq u →
    approximationError m u ≤ approximationError m v

theorem main :
    ∃ (d : ℕ) (m : Fin (d + 1) → ℝ),
      LinearIndependent ℚ (Fin.cons (1 : ℝ) m : Fin ((d + 1) + 1) → ℝ) ∧
      ∀ u : Fin (d + 1) → ℤ, IsBest m u → u (Fin.last d) = 0 := by
  sorry

end OMA.S_mo_195475