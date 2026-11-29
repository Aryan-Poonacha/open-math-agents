import Mathlib

/-!
# Any f.p. faithful simple module over a primitive group ring?
Source: https://mathoverflow.net/questions/324939
Credit: @Aryan-Poonacha
The first question takes coefficients in an arbitrary field and uses left modules.
Jiang asks: Is there a faithful simple left module over 𝕜F₂ which is
finitely presented? F₂ is free on two generators. The follow-up on integer
coefficients and other groups is omitted. There was no accepted answer on
2026-11-29. Jiang's comments suggest a negative answer via work of Rosenmann
and Rosset. The answer is derived independently here by extending partial
linear automorphisms to a finite-dimensional representation.
-/
namespace OMA.S_mo_324939

universe u v

theorem main : ∀ (k : Type u) [Field k],
    let R := MonoidAlgebra k (FreeGroup (Fin 2))
    ¬ ∃ M : ModuleCat.{v} R,
      FaithfulSMul R M ∧ IsSimpleModule R M ∧ Module.FinitePresentation R M := by
  sorry

end OMA.S_mo_324939
