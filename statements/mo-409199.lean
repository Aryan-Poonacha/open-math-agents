import Mathlib

/-!
# Approximation of Grassmanian cubatures through random noise

Source: https://mathoverflow.net/questions/409199
Credit: @Aryan-Poonacha

The first question asks:
If I take $c_1,....c_D$ independently (say from the $\mathcal U\left(\mathbb S(\mathbb R^d)\right)$ distribution, or even the $\mathcal U\left(\mathbb S_+(\mathbb R^d)\right)$ distribution), will the set of polynomials $\left\{P_{c_i}^{n}, i \in 1,...,D\right\}$ be a basis of $\text{Hom}_n$ ?
Here $P_c^n(x)=\langle c,x\rangle^n$. The probabilistic assertion is almost sure.
The second question, about the projection loss with fewer draws, is left out.
There was no accepted answer on 2026-11-29. The answer and proof are this
submission's own.

Index the rows and columns by all exponent vectors of total degree n.
In the usual monomial basis the multinomial theorem gives the coefficient row
defined below. These D polynomials form a basis precisely when the determinant
of their D by D coefficient matrix is nonzero. Independently uniform directions
are obtained by radial projection from the product of punctured unit balls,
with the optional restriction to the positive orthant in every factor.
-/

namespace OMA.S_mo_409199

open MeasureTheory

abbrev Exponent (d n : ℕ) :=
  {a : Fin d → Fin (n + 1) // (∑ j, (a j).val) = n}

noncomputable def coeffFactor {d n : ℕ} (a : Exponent d n) : ℝ :=
  (n.factorial : ℝ) / ∏ j, (a.val j).val.factorial

noncomputable def coeffMatrix {d n : ℕ} (c : Exponent d n → Fin d → ℝ) :
    Matrix (Exponent d n) (Exponent d n) ℝ :=
  Matrix.of fun i a => coeffFactor a * ∏ j, c i j ^ (a.val j).val

def sampleRegion (d n : ℕ) (orthant : Bool) : Set (Exponent d n → Fin d → ℝ) :=
  {z | ∀ i, (∑ j, z i j ^ 2) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (orthant = true → ∀ j, 0 ≤ z i j)}

noncomputable def radial {d n : ℕ} (z : Exponent d n → Fin d → ℝ) (i : Exponent d n)
    (j : Fin d) : ℝ := z i j / Real.sqrt (∑ k, z i k ^ 2)

noncomputable def directionLaw (d n : ℕ) (orthant : Bool) :
    Measure (Exponent d n → Fin d → ℝ) :=
  let B := sampleRegion d n orthant
  Measure.map radial ((volume B)⁻¹ • volume.restrict B)

theorem main : ∀ (d n : ℕ), 0 < d → ∀ orthant : Bool,
    ∀ᵐ c ∂(directionLaw d n orthant), (coeffMatrix c).det ≠ 0 := by
  sorry

end OMA.S_mo_409199
