import Mathlib
/-!
# Double tangent space as direct sum of tangent spaces
Source: https://mathoverflow.net/questions/510530
Credit: @Aryan-Poonacha
Is there a canonical way to identify $T_vTM$ with $T_pM \oplus T_pM$?
The embedded-space characterization, its relation to a splitting, and the reference request are left out. There was no accepted answer on 2026-11-29. The pointwise shearing obstruction and its proof here are this submission’s own.
Canonical means that diffeomorphisms intertwine the pointwise real linear identifications.
The direct sum of two tangent spaces is represented by their product.
-/
namespace OMA.S_mo_510530

open Bundle
open scoped Manifold ContDiff

def Identifications : Type 1 :=
  ∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (v : TangentBundle 𝓘(ℝ, E) M),
    TangentSpace ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) v ≃ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, E) v.proj × TangentSpace 𝓘(ℝ, E) v.proj)

theorem main :
    ¬ ∃ S : Identifications,
      ∀ (E M F N : Type)
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
        let I := 𝓘(ℝ, E)
        let J := 𝓘(ℝ, F)
        ∀ (f : M ≃ N), ContMDiff I J ∞ (f : M → N) →
          ContMDiff J I ∞ (f.symm : N → M) →
          ∀ (v : TangentBundle I M) (z : TangentSpace (I.prod I) v),
            S F N (tangentMap I J (f : M → N) v)
              (mfderiv (I.prod I) (J.prod J) (tangentMap I J (f : M → N)) v z) =
            (mfderiv I J (f : M → N) v.proj (S E M v z).1,
             mfderiv I J (f : M → N) v.proj (S E M v z).2) := by
  sorry

end OMA.S_mo_510530
