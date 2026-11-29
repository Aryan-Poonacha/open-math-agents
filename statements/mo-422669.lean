import Mathlib

/-!
# Is a fixed subgroup of a compact Lie group cotorally included in finitely many conjugacy classes?

Source: https://mathoverflow.net/questions/422669
Credit: @Aryan-Poonacha

Suppose we fix H ≤ G a subgroup, then are the conjugacy classes of the
subgroups K ≤ G such that H ≤ct K finitely many? All subgroups under
consideration are closed. A compact quotient is a torus exactly when there is
a continuous surjective homomorphism onto a finite product of circles with
the prescribed kernel. There are no further asks. There was no accepted
answer on 2026-11-29 UTC. Two comments give negative examples, including the
two-torus. I give an explicit family and an independent formal disproof.
-/

namespace OMA.S_mo_422669

open scoped Manifold ContDiff

def Cotoral {G : Type} [Group G] [TopologicalSpace G] (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∃ (r : ℕ) (q : K →* (Fin r → Circle)), Continuous q ∧
    Function.Surjective q ∧ ∀ x : K, q x = 1 ↔ (x : G) ∈ H

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [ChartedSpace M G] [BoundarylessManifold I G]
    [LieGroup I ∞ G] (H : Subgroup G), IsClosed (H : Set G) →
    ∃ s : Finset (Subgroup G), ∀ K : Subgroup G, IsClosed (K : Set G) → Cotoral H K →
      ∃ L ∈ s, ∃ g : G, ∀ x : G, x ∈ K ↔ g*x*g⁻¹ ∈ L := by
  sorry

end OMA.S_mo_422669
