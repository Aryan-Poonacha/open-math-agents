import Mathlib

/-!
# Extending monads along dense functors

Source: https://mathoverflow.net/questions/321909
Credit: @Aryan-Poonacha

Is it possible to equip the left Kan extension of jT along j with a monad structure?
In general the answer is negative. The counterexample can be taken in small categories.
The later questions about Proposition 1, its hypothesis and additional sufficient
conditions are omitted. There was no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_321909

open CategoryTheory CategoryTheory.Limits

theorem main : ∃ (A : Type) (_ : SmallCategory A) (B : Type) (_ : SmallCategory B)
    (_ : HasColimits B) (j : A ⥤ B), j.Full ∧ j.Faithful ∧ j.IsDense ∧
    ∃ (T : CategoryTheory.Monad A) (L : B ⥤ B) (η : T.toFunctor ⋙ j ⟶ j ⋙ L),
      L.IsLeftKanExtension η ∧ ¬ ∃ M : CategoryTheory.Monad B, M.toFunctor = L := by
  sorry

end OMA.S_mo_321909
