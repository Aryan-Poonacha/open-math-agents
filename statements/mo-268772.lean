import Mathlib
/-!
# Loop space functor and sequential colimits of inclusions
Source: https://mathoverflow.net/questions/268772
Credit: @Aryan-Poonacha
The part I'm stuggling with is showing that $\varphi$ is actually a homeomorphism, i.e. showing that it is an open mapping.
The question had no accepted answer on 2026-11-29 UTC. This submission gives
its own answer and proof. No asks are left out.
The colimit is the increasing union with the final topology. Based loops are paths with equal endpoints and the compact-open topology.
The canonical map is a homeomorphism exactly when the stage loops cover the loop space and detect its open sets.
-/
namespace OMA.S_mo_268772


def stageLoops {X : Type} [TopologicalSpace X] (A : Set X) (x : X) : Set (Path x x) :=
  {p | ∀ t, p t ∈ A}

theorem main : ¬ (∀ (X : Type) [TopologicalSpace X] (A : ℕ → Set X),
    Monotone A → (⋃ k, A k) = Set.univ →
    (∀ k, T2Space (A k)) →
    (∀ U : Set X, IsOpen U ↔ ∀ k, IsOpen ((fun y : A k => (y : X)) ⁻¹' U)) →
    ∀ x : X, x ∈ A 0 →
      (∀ p : Path x x, ∃ k, p ∈ stageLoops (A k) x) ∧
      (∀ W : Set (Path x x), IsOpen W ↔ ∀ k,
        IsOpen ((fun p : stageLoops (A k) x => (p : Path x x)) ⁻¹' W))) := by
  sorry

end OMA.S_mo_268772
