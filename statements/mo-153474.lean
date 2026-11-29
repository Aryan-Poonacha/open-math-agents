import Mathlib

/-!
# Comparing locally ringed spaces and presheaves on Aff
Source: https://mathoverflow.net/questions/153474
Credit: @Aryan-Poonacha
Is there a non-scheme locally ringed space $X$, such that $X(\_)$ is representable by a scheme?
The question had no accepted answer on 2026-11-29. The example and proof are this submission’s own. Q2, on essential surjectivity, is left out.
Q1 uses natural bijections on all affine test schemes and all morphisms between them.
A non-scheme is a locally ringed space isomorphic to no scheme.
-/

namespace OMA.S_mo_153474

open CategoryTheory AlgebraicGeometry

theorem main :
    ∃ (X : LocallyRingedSpace.{0}) (Y : Scheme.{0}),
      (∀ Z : Scheme.{0}, ¬ Nonempty (X ≅ Z.toLocallyRingedSpace)) ∧
      ∃ e : ∀ (A : Scheme.{0}), IsAffine A →
          ((A.toLocallyRingedSpace ⟶ X) ≃
            (A.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)),
        ∀ (A B : Scheme.{0}) (hA : IsAffine A) (hB : IsAffine B)
          (u : A.toLocallyRingedSpace ⟶ B.toLocallyRingedSpace)
          (v : B.toLocallyRingedSpace ⟶ X),
          e A hA (u ≫ v) = u ≫ e B hB v := by
  sorry

end OMA.S_mo_153474
