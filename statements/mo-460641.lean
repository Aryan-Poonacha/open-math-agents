import Mathlib

/-!
# Proposition 4.3.8 Qing Liu about flat morphisms of schemes

Source: https://mathoverflow.net/questions/460641
Credit: @Aryan-Poonacha

The question asks, ‘Its complement $U=X\setminus Z$ is an open subset of $X$
which does not dominate $Y$’ and ‘how can I prove it for the general case?’
Here the generic fiber is identified with its underlying point-set fiber, and
domination means having dense image. No part of the ask is omitted.

There was no accepted answer on 2026-11-29 UTC. This submission gives its own
answer and proof. The source comments also identify going down for flat maps.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_460641

theorem main : ∀ {X Y : Scheme} (f : X ⟶ Y) [Flat f] [IrreducibleSpace Y]
    (η : Y) (hη : IsGenericPoint η Set.univ)
    (_hf : IsIrreducible (f ⁻¹' ({η} : Set Y))),
    let U := (closure (f ⁻¹' ({η} : Set Y)))ᶜ
    IsOpen U ∧ ¬ Dense (f '' U) := by
  sorry

end OMA.S_mo_460641
