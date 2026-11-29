import Mathlib
/-!
# Base change of the category fibred in groupoids
Source: https://mathoverflow.net/questions/486421
Credit: @Aryan-Poonacha
The source asks: Whether it is true:
\begin{equation}
p:\mathcal{Z}\times_XX'\rightarrow \mathcal{Z}
\end{equation}
is a category fibred in groupoids over $\mathcal{Z}$ via $p$.
There are no further asks. There was no accepted answer
when read on 2026-11-29. The answer and proof are this submission's own.

Over X presents the representable over Sch/S. The costructured arrow records a factorization through f.
A category fibred in groupoids is equivalently a fibration whose projection reflects isomorphisms.
-/
namespace OMA.S_mo_486421

open CategoryTheory CategoryTheory.Functor

universe u v w

theorem main : ∀ {S : AlgebraicGeometry.Scheme.{u}} {X X' : Over S}
    (f : X' ⟶ X) {Z : Type w} [Category.{v} Z] (F : Z ⥤ Over X)
    (hfib : IsFibered (F ⋙ Over.forget X))
    (hgrp : (F ⋙ Over.forget X).ReflectsIsomorphisms),
    IsFibered (CostructuredArrow.proj F (Over.mk f)) ∧
      (CostructuredArrow.proj F (Over.mk f)).ReflectsIsomorphisms := by
  sorry

end OMA.S_mo_486421
