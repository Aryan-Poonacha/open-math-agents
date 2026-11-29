import Mathlib

/-!
# Separating vector on dense subalgebra

Source: https://mathoverflow.net/questions/328517
Credit: @Aryan-Poonacha

The algebra and its subalgebra act on the same Hilbert space. Strong operator convergence
is pointwise norm convergence there.
-/
namespace OMA.S_mo_328517
open Set
universe u

def Separates {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Set (H →L[ℂ] H)) (x : H) : Prop := ∀ A ∈ S, A x = 0 → A = 0

theorem main : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (U : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)),
    (U : Set (H →L[ℂ] H)) ⊆ M →
    (∀ A ∈ M, (fun x : H => A x) ∈ closure ((fun T : H →L[ℂ] H => fun x => T x) '' U)) →
    (∃ x : H, Separates (U : Set (H →L[ℂ] H)) x) → ∃ y : H, Separates (M : Set (H →L[ℂ] H)) y := by
  sorry

end OMA.S_mo_328517
