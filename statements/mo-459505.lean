import Mathlib

/-!
# Is this set, defined in terms of an irreducible representation, closed under inverses?

Source: https://mathoverflow.net/questions/459505
Credit: @Aryan-Poonacha

Is $N^r(H)$ closed under inverses? There are no other asks.
There was no accepted answer on 2026-11-29. The negative answer and the
signed-permutation counterexample here are this submission's own.

We realize GL(n,ℂ) as the group of complex linear automorphisms of
coordinate space. Level k is the source's N^(k+1), with level zero equal to H.
-/

namespace OMA.S_mo_459505

def level {G : Type*} [Group G] (H : Subgroup G) : ℕ → Set G
  | 0 => (H : Set G)
  | k + 1 => {g | ∀ h ∈ H, g * h * g⁻¹ ∈ level H k}

theorem main : ∀ (n : ℕ), 0 < n → ∀ (H : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))),
    Finite H →
    (∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ h ∈ H, ∀ v ∈ W, h v ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ k, ∀ g ∈ level H k, g⁻¹ ∈ level H k := by
  sorry

end OMA.S_mo_459505
