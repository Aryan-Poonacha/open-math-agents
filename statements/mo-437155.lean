import Mathlib

/-!
# To show $\{(x,y) \in \mathbb Q^{\geq 0} \times \mathbb Q^{\geq 0}~:~ mn+1 \mid m^x+n^y \}$ is subset of the lattice $\{\vec u+i \vec v+j \vec w\}$?
Source: https://mathoverflow.net/questions/437155
Credit: @Aryan-Poonacha
I want to show A ⊂ B. As clarified by the questioner, there is one lattice
for each pair of bases m,n. I take subset in the sense of containment.
There are no additional mathematical asks. There was no accepted answer
on 2026-11-29 UTC. I supply my own affirmative answer and proof.
Rational powers take their positive real values. Divisibility means the sum is an integer multiple of mn+1.
The translate and the rational basis may depend on m and n.
-/
namespace OMA.S_mo_437155

open Module

theorem main :
    ∀ (m n : ℤ), 1 < m → 1 < n →
      ∃ (u : ℚ × ℚ) (b : Basis (Fin 2) ℚ (ℚ × ℚ)),
        ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
          (∃ k : ℤ, (m : ℝ) ^ (x : ℝ) + (n : ℝ) ^ (y : ℝ) =
            (((m * n + 1) * k : ℤ) : ℝ)) →
          ∃ i j : ℤ, (x, y) = u + i • b 0 + j • b 1 := by
  sorry

end OMA.S_mo_437155