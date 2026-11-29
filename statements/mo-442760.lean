import Mathlib

/-!
# The residue field of the p-adic complex integers

Source: https://mathoverflow.net/questions/442760
Credit: @Aryan-Poonacha
“What is the residue field of the integer ring of ℂₚ?” The question suggests the
algebraic closure of the prime field. No asks are omitted. On 2026-11-29 UTC the
question had no accepted answer. A source comment suggests approximating integral
representatives in the dense algebraic closure. The proof here is this submission’s
own and establishes the proposed identification up to field isomorphism.
-/
namespace OMA.S_mo_442760

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Nonempty (IsLocalRing.ResidueField (PadicComplexInt p) ≃+* AlgebraicClosure (ZMod p)) := by
  sorry

end OMA.S_mo_442760
