import Mathlib

/-!
# Gram-Schmidt map as a Riemannian submersion

Source: https://mathoverflow.net/questions/326228
Credit: @Aryan-Poonacha

Is $f$ a Riemannian submersion with respect to these Riemannian structures?
No. I read the question and all twenty comments on 2026-11-29 UTC.
There was no accepted answer. Ali Taghavi raised the possibility of a negative
answer on 2019-03-28. The counterexample and proof argument are this
submission's own. The second question, about changing the metrics, is omitted.

Positive-diagonal QR specifies ordinary column Gram-Schmidt uniquely.
The invertible matrices form an open set, so the ambient derivative is
independent of the extension to singular matrices. Left translation
transports the Frobenius unit ball to each tangent space. A linear map
between finite-dimensional inner product spaces is a Riemannian submersion
at the tangent-space level exactly when it maps the closed unit ball onto
the target closed unit ball.
-/
namespace OMA.S_mo_326228

open scoped BigOperators

theorem main :
    ¬ (∀ n : ℕ,
      ∃ q : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ),
        ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
          let Q : Matrix (Fin n) (Fin n) ℝ := q A
          let R : Matrix (Fin n) (Fin n) ℝ := Q.transpose * A
          let ball : Set (Matrix (Fin n) (Fin n) ℝ) :=
            {H | (∑ i, ∑ j, (H i j) ^ 2) ≤ 1}
          Q.transpose * Q = 1 ∧
          (∀ i j : Fin n, j < i → R i j = 0) ∧
          (∀ i : Fin n, 0 < R i i) ∧
          (∀ m : ℕ, ContDiffAt ℝ m q A) ∧
          ∃ L : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ),
            HasFDerivAt q L A ∧
            ((fun H : Matrix (Fin n) (Fin n) ℝ =>
                L (A * H : Matrix (Fin n) (Fin n) ℝ)) '' ball) =
              ((fun K : Matrix (Fin n) (Fin n) ℝ =>
                (Q * K : Matrix (Fin n) (Fin n) ℝ)) ''
                {K ∈ ball | K.transpose = -K})) := by
  sorry

end OMA.S_mo_326228
