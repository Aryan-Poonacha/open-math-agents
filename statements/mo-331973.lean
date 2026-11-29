import Mathlib
/-!
# On a weak notion of sheaves on topological spaces
Source: https://mathoverflow.net/questions/331973
Credit: @Aryan-Poonacha
The first question asks: Does the category of weak sheaves constitute an
(elementary) topos? The further questions about other sheaf properties and
abelian groups are left out. There was no accepted answer on 2026-11-29.
The answer and proof are this submission's own. A source comment suggested
examining a discrete three-point space.
-/
namespace OMA.S_mo_331973

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

def Weak (X : TopCat.{u}) (F : (Opens X)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (ι : Type u) (U : ι → Opens X), iSup U = ⊤ →
    ∀ s : (i : ι) → F.obj (op (U i)),
      (∀ i j, F.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        F.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j)) →
      ∃! t : F.obj (op (⊤ : Opens X)),
        ∀ i, F.map (homOfLE (le_top : U i ≤ ⊤)).op t = s i

abbrev WeakSheaves (X : TopCat.{u}) :=
  ObjectProperty.FullSubcategory (Weak X)

theorem main :
    ¬ (∀ X : TopCat.{0},
      let C := WeakSheaves X
      ∃ h : HasFiniteLimits C,
        letI : HasFiniteLimits C := h
        (∀ A B : C, ∃ (E : C) (e : (E ⨯ A) ⟶ B),
          ∀ (Z : C) (g : (Z ⨯ A) ⟶ B), ∃! k : Z ⟶ E,
            Limits.prod.map k (𝟙 A) ≫ e = g) ∧
        HasSubobjectClassifier C) := by
  sorry

end OMA.S_mo_331973
