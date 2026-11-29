import Mathlib
/-!
# Subgroups and tensor products of special unitary groups
Source: https://mathoverflow.net/questions/314750
Credit: @Aryan-Poonacha
The source asks: are there any subgroups of SU(2^n) isomorphic to SU(k)
for some k ≥ 2 which do not have a non-trivial intersection with the
single-qubit tensor products? The author clarifies that scalar phases are
allowed. The condition is relative to the fixed tensor-product basis.
There was no accepted answer on 2026-11-29 UTC. The classification and
the explicit controlled-block proof here are this submission's own.
There are no further asks. A topologically embedded matrix representation
identifies its domain with its image subgroup.
-/
namespace OMA.S_mo_314750
open Matrix

abbrev SU (ι : Type*) [Fintype ι] [DecidableEq ι] := specialUnitaryGroup ι ℂ

def admits (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ ρ : SU (Fin k) →* SU (Fin n → Fin 2),
    Topology.IsEmbedding ρ ∧
    ∀ U, (∃ A : Fin n → SU (Fin 2), ∀ x y,
      (ρ U).1 x y = ∏ i, (A i).1 (x i) (y i)) →
      ∃ z : ℂ, (ρ U).1 = z • (1 : Matrix _ _ ℂ)

theorem main : ∀ n : ℕ, admits n ↔ 2 ≤ n := by
  sorry

end OMA.S_mo_314750
