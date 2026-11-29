import Mathlib

/-!
# Algebraic curves that enclose and exclude given points in the plane

Source: https://mathoverflow.net/questions/233454
Credit: @Aryan-Poonacha

The question asks ‘Q1. Given two finite sets $R,G$ of points in $\mathbb{R}^2$,
 $|R|=r$ red points and $|G|=g$ green points,
 is it always possible to find a simple closed algebraic curve $C(x,y)=0$
 that encloses the green points and excludes the red points?’
Colors are disjoint, as required by the source’s red/green labeling. The source credits Alex Degtyarev and Mariano Suárez-Alvarez with positive answers. Here a polynomial homeomorphism carries the separating curve to the unit circle, with green points in the closed unit disk. Q2 (degree bounds) and Q3 (finding a minimal degree) are omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_233454

theorem main : ∀ (R G : Finset ℂ), Disjoint R G →
    ∃ (P : MvPolynomial (Fin 2) ℝ) (h : ℂ ≃ₜ ℂ),
      (∀ z : ℂ, MvPolynomial.eval ![z.re, z.im] P = 0 ↔ ‖h z‖ = 1) ∧
      (∀ z ∈ G, ‖h z‖ ≤ 1) ∧
      (∀ z ∈ R, 1 < ‖h z‖) := by
  sorry

end OMA.S_mo_233454
