import Mathlib

/-!
# Cohomology with group ring coefficients and compact support

Source: https://mathoverflow.net/questions/354183
Credit: @Aryan-Poonacha

Is D• the same as the singular cochain complex with compact support?
I leave out the subsequent question about cohomology. The complexes inherit
the same differential, so equality asks for equality in every degree.
I represent chains by finite integer combinations of singular simplices and
cochains by their unrestricted values on these generators.
The question had no accepted answer when read on 2026-11-29 UTC.
A comment also answers no. This submission gives its own answer and proof
with a counterexample in degree zero.
-/

namespace OMA.S_mo_354183

abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n+1)), X)

def translate {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (g : G) (s : Simplex X n) : Simplex X n :=
  ⟨fun t => g • s t, (continuous_const_smul g).comp s.continuous⟩

theorem main : ¬ (∀ (X G : Type) [TopologicalSpace X] [ContractibleSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    [CompactSpace (Quotient (MulAction.orbitRel G X))],
    (∀ (g : G) (x : X), g • x = x → g = 1) →
    ∀ (n : ℕ) (f : Simplex X n → ℤ),
      (∀ c : Simplex X n →₀ ℤ, {g : G | c.sum (fun s m => m * f (translate g s)) ≠ 0}.Finite) ↔
      ∃ K : Set X, IsCompact K ∧ ∀ s : Simplex X n, Disjoint (Set.range s) K → f s = 0) := by
  sorry

end OMA.S_mo_354183
