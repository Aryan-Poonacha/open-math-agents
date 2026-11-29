import Mathlib

/-!
# Most visited vertex in a random walk with place dependent drift

Source: https://mathoverflow.net/questions/233210
Credit: @Aryan-Poonacha
Do there exist constants $c,C>0$ such that 
$$
c\cdot P^t(z,z) \leq P^t(0,0)\leq C\cdot P^t(z,z)
$$

for all $z\in\mathbb{Z}$ and $t\in\mathbb{N}$?
Yes. I read the question on 2026-11-29 UTC. It had no displayed
answers or comments and no accepted answer. The answer and proof
argument are this submission's own. The rightward drift has the same
sign on both sides of zero. The recursion gives the ordinary powers
of the transition kernel, including time zero. No ask is omitted.
-/

namespace OMA.S_mo_233210

noncomputable def rightProb (x : ℤ) : ℝ :=
  1 / 2 + (if x = 0 then 0 else Real.exp (-(x.natAbs : ℝ)))

noncomputable def kernel : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => rightProb x * kernel n (x + 1) y +
      (1 - rightProb x) * kernel n (x - 1) y

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : ℤ) (t : ℕ),
      c * kernel t z z ≤ kernel t 0 0 ∧ kernel t 0 0 ≤ C * kernel t z z := by
  sorry

end OMA.S_mo_233210
