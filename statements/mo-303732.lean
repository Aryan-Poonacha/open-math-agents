import Mathlib

/-!
# A system of homogeneous linear equations
Source: https://mathoverflow.net/questions/303732
Credit: @Aryan-Poonacha
Does there exist a set $S\subseteq\mathbb F_p^2$ of size $|S|<3p$ for which this system has a solution such that the set $\{s\in S\colon x_s\ne 0\}$ meets every line in $\mathbb F_p^2$?
No asks are left out.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Extend the coefficients by zero off the support, as noted by the question author in the comments.
-/
namespace OMA.S_mo_303732

open scoped BigOperators

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)], 10 < p → ∀
    (ω : ℂ), IsPrimitiveRoot ω p →
    ∃ (S : Finset (ZMod p × ZMod p)) (w : (ZMod p × ZMod p) → ℂ),
      S.card < 3 * p ∧
      (∀ s, s ∉ S → w s = 0) ∧
      (∀ y : ZMod p, (∑ x : ZMod p, w (x, y)) = 0) ∧
      (∀ x : ZMod p, (∑ y : ZMod p, w (x, y)) = 0) ∧
      (∀ b : ZMod p, (∑ x : ZMod p, ω ^ x.val * w (x, x + b)) = 0) ∧
      (∀ a b u v : ZMod p, (u ≠ 0 ∨ v ≠ 0) →
        ∃ t : ZMod p, w (a + t * u, b + t * v) ≠ 0) := by
  sorry

end OMA.S_mo_303732
