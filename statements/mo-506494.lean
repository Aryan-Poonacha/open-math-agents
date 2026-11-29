import Mathlib

/-!
# Bohr compactification vs Stone-Čech compactification for the Bohr topology

Source: https://mathoverflow.net/questions/506494

The question: let `G` be a locally compact Abelian group and `G'` the group of its continuous
characters. Let `σ(G, G')` be the Bohr topology on `G`, the weakest topology for which every
character in `G'` is continuous. Let `H` be the closure in the uniform norm of the linear span of
`G'`. The ask, in the words of the question: Is it true in general that
`H = C_b(G, σ(G, G'))`? (*)

Answer stated here: no. The statement is the negation of the ask: it is not true that (*) holds for
every locally compact Hausdorff abelian group `G`.

How the statement reads the question. A continuous character is a continuous homomorphism from `G`
to the unit circle (`ContinuousMonoidHom G Circle`), seen as a complex function on `G`. The first
set is `H`: the functions `f : G → ℂ` that are uniform limits of elements of the complex linear
span of the characters. The second set is `C_b(G, σ(G, G'))`: the bounded functions that are
continuous for the Bohr topology, which is the infimum of the topologies induced by the characters.
Locally compact groups are taken Hausdorff, as usual.

Left out: the equivalent form of the question in terms of the Bohr and Stone-Čech
compactifications, and the requests for references, for an example on `G = ℝ` and for conditions
that give equality.

The question had no accepted answer when read on 2026-11-29 UTC.
The answer and the proof given for this statement are this submission's own, not taken from the
source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_506494

theorem main : ¬ ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G],
    {f : G → ℂ | ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ Submodule.span ℂ (Set.range
        (fun (χ : ContinuousMonoidHom G Circle) (x : G) => (χ x : ℂ))),
        ∀ x : G, ‖f x - g x‖ < ε} =
    {f : G → ℂ | (∃ M : ℝ, ∀ x : G, ‖f x‖ ≤ M) ∧
      @Continuous G ℂ
        (⨅ χ : ContinuousMonoidHom G Circle,
          TopologicalSpace.induced (fun x : G => χ x) inferInstance)
        inferInstance f} := by
  sorry

end OMA.S_mo_506494
