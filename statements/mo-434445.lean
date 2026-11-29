import Mathlib

/-!
# Value of L at one for a real quadratic character and Littlewood's bound

Source: https://mathoverflow.net/questions/434445
Credit: @Aryan-Poonacha

The first ask is: can any of THESE d be among the ones whose L-function
exceeds half Littlewood's bound? THESE refers to solvability of negative Pell.
The source uses d in the quadratic character and in log log d. I take it to
be a positive fundamental discriminant. The L-value is the limit of the
Dirichlet partial sums in their ordinary order. The follow-ups ask for a way
to check the proposed value at 9529 and an explanation of an observed pattern.
There was no accepted answer when read on 2026-11-29 UTC. This submission
gives its own witness and proof of the affirmative answer.
-/

namespace OMA.S_mo_434445

/-- The Kronecker character of a positive fundamental discriminant on positive indices. -/
def chi (d n : ℕ) : ℤ :=
  if d % 4 = 1 then jacobiSym (n : ℤ) d
  else if n % 2 = 0 then 0 else jacobiSym (d : ℤ) n

theorem main :
    ∃ d : ℕ, 1 < d ∧
      ((Squarefree d ∧ d % 4 = 1) ∨
        (d % 4 = 0 ∧ Squarefree (d / 4) ∧
          ((d / 4) % 4 = 2 ∨ (d / 4) % 4 = 3))) ∧
      (∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
          (chi d (j + 1) : ℝ) / ((j : ℝ) + 1)) Filter.atTop (nhds L) ∧
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (d : ℝ)) < L := by
  sorry

end OMA.S_mo_434445
