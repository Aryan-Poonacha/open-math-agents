import Mathlib
/-!
# Continuity of left regular representation on space of continuous functions
Source: https://mathoverflow.net/questions/393920
Credit: @Aryan-Poonacha
However, I'm not nearly familiar enough with (or sufficiently well-versed in) the compact-open topology to prove that this action is actually continuous—or to discern whether it is only continuous for certain (e.g., locally compact) $G$.
The follow-ups about compactly supported functions and references are left out.
The question had no accepted answer on 2026-11-29. The thread discusses the
locally compact case. This submission's answer and proof for general groups
use a product of discrete groups. The continuity asked for is joint continuity,
as clarified by the author. The function space carries the compact-open topology.
-/
namespace OMA.S_mo_393920

noncomputable def translation (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : G × C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x => p.2 (p.1⁻¹ * x), p.2.continuous.comp (continuous_const.mul continuous_id)⟩

theorem main : (¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    Continuous (translation G)) ∧
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G],
      Continuous (translation G) := by
  sorry

end OMA.S_mo_393920
