import Mathlib
/-!
# Dimension of highest discriminants of a morphism
Source: https://mathoverflow.net/questions/368831
Is it true that $\text{dim}f(Z)=r$ (generic smooth theorem tells us it is $\leq r$).
The counterexample answers the request for a quick affine example. The updated question for proper flat holomorphic maps is omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Smooth affine varieties are presented by prime ideals over ℂ, with closed points given by common zeros.
Jacobian rows compute tangent rank, and the vanishing ideal of the image computes its closure dimension.
-/
namespace OMA.S_mo_368831

noncomputable def gradientAt {n : ℕ} (p : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval p (MvPolynomial.pderiv i g)

noncomputable def tangentRank {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (F : Fin m → MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) : ℕ :=
  let U := Submodule.span ℂ (gradientAt p '' (I : Set (MvPolynomial (Fin n) ℂ)))
  let V := Submodule.span ℂ (Set.range (fun j => gradientAt p (F j)))
  Module.finrank ℂ ↥(U ⊔ V) - Module.finrank ℂ ↥U

theorem main :
    ¬ (∀ (n m : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
        (J : Ideal (MvPolynomial (Fin m) ℂ)),
      I.IsPrime → J.IsPrime →
      Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ I) →
      Algebra.Smooth ℂ (MvPolynomial (Fin m) ℂ ⧸ J) →
      ∀ (φ : (MvPolynomial (Fin m) ℂ ⧸ J) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I))
        (F : Fin m → MvPolynomial (Fin n) ℂ),
      (∀ j, φ (Ideal.Quotient.mk J (MvPolynomial.X j)) = Ideal.Quotient.mk I (F j)) →
      (letI := φ.toRingHom.toAlgebra
       Module.Flat (MvPolynomial (Fin m) ℂ ⧸ J) (MvPolynomial (Fin n) ℂ ⧸ I)) →
      let X : Set (Fin n → ℂ) := {p | ∀ g ∈ I, MvPolynomial.eval p g = 0}
      ∀ p ∈ X, (∀ q ∈ X, tangentRank I F p ≤ tangentRank I F q) →
        let Z := {q : Fin n → ℂ | q ∈ X ∧ tangentRank I F q = tangentRank I F p}
        let K : Ideal (MvPolynomial (Fin m) ℂ) :=
          ⨅ q : Z, RingHom.ker (MvPolynomial.eval (fun j => MvPolynomial.eval q.1 (F j)))
        ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ K) = ↑(tangentRank I F p)) := by
  sorry

end OMA.S_mo_368831
