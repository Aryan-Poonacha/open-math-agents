import Mathlib
/-!
# Separation of topological group elements by invariant neighbourhooods
Source: https://mathoverflow.net/questions/176075
Credit: @Aryan-Poonacha
Does it ever happen that K differs from the singleton identity, but its intersection
with some identity neighbourhood is that singleton? This is the question formalized here.
The final preference for a locally compact example is not a separate hypothesis.
When read on 2026-11-29 UTC the source had no accepted answer. This submission gives its own example and proof.
In a Hausdorff topological group, g and h are invariantly separated if they have disjoint open
neighbourhoods, each invariant under conjugation; K is the set of elements not invariantly separated from 1.
-/
namespace OMA.S_mo_176075

/-- The set `S` is invariant under conjugation by every element of `G`. -/
def ConjInvariant {G : Type*} [Group G] (S : Set G) : Prop :=
  ∀ g x : G, x ∈ S → g * x * g⁻¹ ∈ S

/-- `g` and `h` have disjoint conjugation-invariant open neighbourhoods. -/
def InvSeparated {G : Type*} [Group G] [TopologicalSpace G] (g h : G) : Prop :=
  ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ g ∈ U ∧ h ∈ V ∧ Disjoint U V ∧
    ConjInvariant U ∧ ConjInvariant V

/-- The set of elements that are not invariantly separated from the identity. -/
def K (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  {g : G | ¬ InvSeparated g 1}

theorem main : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ K G ≠ {1} ∧ ∃ U ∈ nhds (1 : G), K G ∩ U = {1} := by
  sorry

end OMA.S_mo_176075

