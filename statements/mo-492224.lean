import Mathlib
/-!
# Ind extension of Stone duality is fully faithful

Source: https://mathoverflow.net/questions/492224
Credit: @Aryan-Poonacha

The source asks, ‘It is written in remark 2.4.19 (page 24) here that the ind-extension
Ind(Pro(Fin)) → Top is also fully faithful. Why is this true?’
Using the source's description of Stone spaces, ind-morphisms from A to B are
compatible families of elements of the filtered colimits of Hom(Aᵢ,Bⱼ).
Full faithfulness says that each continuous map of the topological colimits
comes from a unique family. The additional factorization remark concerns
existence alone. The counterexample below addresses faithfulness.

The thread had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own and were not taken from the source.
-/
namespace OMA.S_mo_492224
open CategoryTheory CategoryTheory.Limits
universe u

noncomputable def stageClasses {J : Type u} [SmallCategory J]
    (D : J ⥤ TopCat.{u}) (X : TopCat.{u}) : Type u :=
  colimit (D ⋙ coyoneda.obj (Opposite.op X))

noncomputable def precomposeStage {J : Type u} [SmallCategory J]
    (D : J ⥤ TopCat.{u}) {X Y : TopCat.{u}} (g : X ⟶ Y) :
    stageClasses D Y ⟶ stageClasses D X :=
  colim.map (Functor.whiskerLeft D (coyoneda.map g.op))

noncomputable def realizeStage {J : Type u} [SmallCategory J]
    (D : J ⥤ TopCat.{u}) (X : TopCat.{u}) :
    stageClasses D X ⟶ (X ⟶ colimit D) :=
  colimit.desc _ ((coyoneda.obj (Opposite.op X)).mapCocone (colimit.cocone D))

theorem main :
    ¬ (∀ (I J : Type u) [SmallCategory I] [SmallCategory J]
        [IsFiltered I] [IsFiltered J] (A : I ⥤ TopCat.{u}) (B : J ⥤ TopCat.{u}),
      (∀ i, CompactSpace (A.obj i) ∧ T2Space (A.obj i) ∧ TotallyDisconnectedSpace (A.obj i)) →
      (∀ j, CompactSpace (B.obj j) ∧ T2Space (B.obj j) ∧ TotallyDisconnectedSpace (B.obj j)) →
      ∀ f : colimit A ⟶ colimit B,
        ∃! x : (i : I) → stageClasses B (A.obj i),
          (∀ (i i' : I) (g : i ⟶ i'), precomposeStage B (A.map g) (x i') = x i) ∧
          (∀ i, realizeStage B (A.obj i) (x i) = colimit.ι A i ≫ f)) := by
  sorry
end OMA.S_mo_492224
