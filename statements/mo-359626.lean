import Mathlib

/-!
# Is the center of an abelian rigid monoidal category, abelian?

Source: https://mathoverflow.net/questions/359626
Credit: @Aryan-Poonacha
Is the Drinfeld-Majid center of an abelian rigid monoidal category, abelian?
Yes. I read the question, the displayed comments, and AMaths's unaccepted
answer of 2020-05-10 on 2026-11-29 UTC. The question cites Bruguières and
Virelizier. R. van Dobben de Bruyn explained the exact tensor and kernel
argument in comments on 2020-05-07, which AMaths summarized in the answer.
Only the Lean formalization is this submission's own. Abelianness includes
the normality of monomorphisms asked about in the follow-up. The request
for a reference is omitted.
-/

namespace OMA.S_mo_359626

open CategoryTheory CategoryTheory.MonoidalCategory

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C], Nonempty (Abelian (Center C)) := by
  sorry

end OMA.S_mo_359626
