import Mathlib

/-!
# Is there an orbit map without path lifting property?

Source: https://mathoverflow.net/questions/358376
Credit: @Aryan-Poonacha

The author asks: I am looking for an example of a topological group G
acting by homeomorphisms on a metrizable space X such that the orbit map
X → X/G doesn't have the path lifting property, that is, there is a path
in X/G that cannot be lifted to X.

EDIT: Let's also assume that every G-orbit is a closed subset.

No further ask is omitted.
The question had no accepted answer on 2026-11-29 UTC. The answer and
proof for the closed-orbit question here are this submission’s own.
The group law is written additively. Commutativity is not assumed.
-/

namespace OMA.S_mo_358376

open TopologicalSpace

theorem main :
    ∃ (G X : Type) (g : AddGroup G) (tG : TopologicalSpace G) (tX : TopologicalSpace X),
      letI : AddGroup G := g
      letI : TopologicalSpace G := tG
      letI : TopologicalSpace X := tX
      IsTopologicalAddGroup G ∧ MetrizableSpace X ∧
        ∃ a : AddAction G X,
          letI : AddAction G X := a
          let r := AddAction.orbitRel G X
          let q : X → Quotient r := Quotient.mk r
          ContinuousVAdd G X ∧ (∀ x : X, IsClosed (AddAction.orbit G x)) ∧
            ∃ p : unitInterval → Quotient r, Continuous p ∧
              ¬ ∃ l : unitInterval → X, Continuous l ∧ ∀ t, q (l t) = p t := by
  sorry

end OMA.S_mo_358376
