import Mathlib

/-!
# Is a locally finitely generated sheaf of modules finitely generated on sections?

Source: https://mathoverflow.net/questions/196244
Credit: @Aryan-Poonacha
is this claim true and, if yes, how would one go about proving it?
No. On 2026-11-29 UTC I read the question. There were no displayed
comments or answers and no accepted answer. The counterexample and
argument are this submission's own. A finite tuple of sections gives
the images of the standard basis. Sheaf-surjectivity means that each
section lifts locally, while sectionwise surjectivity requires one lift
on the entire subopen. The conditional request for a positive proof
does not apply.
-/

namespace OMA.S_mo_196244

open CategoryTheory Opposite TopologicalSpace
open scoped BigOperators

universe u

def generatedOn {X : TopCat.{u}} (R : X.Presheaf CommRingCat.{u})
    (F : X.Presheaf AddCommGrpCat.{u})
    [∀ U : Opens X, Module (R.obj (op U)) (F.obj (op U))]
    {U V : Opens X} (h : V ≤ U) {n : ℕ} (s : Fin n → F.obj (op U))
    (t : F.obj (op V)) : Prop :=
  ∃ r : Fin n → R.obj (op V), t = ∑ i, r i • F.map (homOfLE h).op (s i)

theorem main :
    ¬ (∀ (X : TopCat.{u}) (R : X.Presheaf CommRingCat.{u})
        (F : X.Presheaf AddCommGrpCat.{u})
        [∀ U : Opens X, Module (R.obj (op U)) (F.obj (op U))],
        R.IsSheaf → F.IsSheaf →
        (∀ (U V : Opens X) (h : V ≤ U) (r : R.obj (op U)) (t : F.obj (op U)),
          F.map (homOfLE h).op (r • t) =
            R.map (homOfLE h).op r • F.map (homOfLE h).op t) →
        (∀ x : X, ∃ U : Opens X, x ∈ U ∧
          ∃ (n : ℕ) (s : Fin n → F.obj (op U)),
            ∀ (V : Opens X) (h : V ≤ U) (t : F.obj (op V)) (y : X), y ∈ V →
              ∃ (W : Opens X) (k : W ≤ V), y ∈ W ∧
                generatedOn R F (k.trans h) s (F.map (homOfLE k).op t)) →
        ∀ x : X, ∃ U : Opens X, x ∈ U ∧
          ∃ (n : ℕ) (s : Fin n → F.obj (op U)),
            ∀ (V : Opens X) (h : V ≤ U) (t : F.obj (op V)),
              generatedOn R F h s t) := by
  sorry

end OMA.S_mo_196244
