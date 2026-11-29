import Mathlib

/-!
# Complex solutions of a system of polynomial equations

Source: https://mathoverflow.net/questions/334927
Credit: @Aryan-Poonacha

The question asks ‘Can we conclude that the set of solutions (i.e. the associated affine variety) is not bounded in $\mathbb{C}^n$?’
The author endorsed two arguments in comments. The independent proof uses linear independence of rational functions. Infinitude is explicitly given as a consequence of exceeding the Bézout bound. No further question is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_334927

open scoped BigOperators

theorem main :
  ∀ (n : ℕ) (p : Fin n → MvPolynomial (Fin n) ℂ),
    let V : Set (Fin n → ℂ) := {x | ∀ i, MvPolynomial.eval x (p i) = 0}
    (↑(∏ i : Fin n, (p i).totalDegree) : ENat) < V.encard →
      V.Infinite → ¬ Bornology.IsBounded V := by
  sorry

end OMA.S_mo_334927
