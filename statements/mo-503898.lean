import Mathlib
/-!
# Locally finite subgroups of amalgamated free products
Source: https://mathoverflow.net/questions/503898
Credit: @Aryan-Poonacha
Can I still claim that M is included in some conjugate of A or B?
The source asks this for arbitrary factors. Its later finite-factor question in
the comments is a separate special case. No accepted answer on 2026-11-29 UTC.
The permutation counterexample and proof here are my own.
The amalgam is the group pushout of two injections. Local finiteness means that
each finite subset lies in a finite subgroup of M.
-/
namespace OMA.S_mo_503898

open CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ∀ (C A B G : GrpCat.{u}) (i : C ⟶ A) (j : C ⟶ B)
        (a : A ⟶ G) (b : B ⟶ G),
      Function.Injective i → Function.Injective j → IsPushout i j a b →
      ∀ M : Subgroup G,
        (∀ s : Finset G, (s : Set G) ⊆ (M : Set G) →
          ∃ H : Subgroup G, H ≤ M ∧ Finite H ∧ (s : Set G) ⊆ (H : Set G)) →
        ∃ t : G,
          (∀ x ∈ M, ∃ y : A, x = t * a y * t⁻¹) ∨
          (∀ x ∈ M, ∃ y : B, x = t * b y * t⁻¹) := by
  sorry

end OMA.S_mo_503898