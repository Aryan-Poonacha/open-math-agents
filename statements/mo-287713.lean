import Mathlib

/-!
# Can a squarefree polynomial in K[x,y] not be squarefree in K[[x]][y]?

Source: https://mathoverflow.net/questions/287713
Credit: @Aryan-Poonacha

Ask: Is it possible for $f\in k[x,y]$ to be square-free in $k[x,y]$ but not in $k[[x]][y]$?
Answer: no. I read the question, its displayed comments and the posted answer
on 2026-11-29 UTC. There was no accepted answer. The answer for an arbitrary
field and the regular-morphism argument come from nfdc23’s comment of
2017-12-04. Only the Lean formalization is this submission’s own.
The inner variable is x and the outer variable is y. No ask is omitted.
-/

namespace OMA.S_mo_287713

theorem main :
    ∀ (k : Type*) [Field k] (f : Polynomial (Polynomial k)),
    Squarefree f → Squarefree (f.map Polynomial.coeToPowerSeries.ringHom) := by
  sorry

end OMA.S_mo_287713
