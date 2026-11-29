import Mathlib

/-!
# Projecting GxG onto subspace with tied irreducible representations

Source: https://mathoverflow.net/questions/311818
Credit: @Aryan-Poonacha

The question asks ‘Does there exist a projection operator which projects onto the subspace where irreps are tied together i.e. take the form $\{|\mu i j\rangle|\mu k l\rangle\}$?’
The Fourier basis and its normalized coefficients are given as in the question. Equal-label basis vectors are fixed, so the mixing matrices in the final display can be identities. No asks are omitted.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_311818

noncomputable def coeff {G L : Type*} [Group G] [Fintype G]
    (d : L → ℕ) (ρ : (μ : L) → G →* Matrix (Fin (d μ)) (Fin (d μ)) ℂ)
    (μ : L) (i j : Fin (d μ)) (g : G) : ℂ :=
  (Real.sqrt ((d μ : ℝ) / (Fintype.card G : ℝ)) : ℂ) * (ρ μ g) i j

theorem main : ∀ {G L : Type*} [Group G] [Fintype G] [Fintype L]
    (d : L → ℕ) (hd : ∀ μ, 0 < d μ)
    (ρ : (μ : L) → G →* Matrix (Fin (d μ)) (Fin (d μ)) ℂ)
    (b : OrthonormalBasis
      ((Σ μ : L, Fin (d μ) × Fin (d μ)) × (Σ ν : L, Fin (d ν) × Fin (d ν)))
      ℂ (EuclideanSpace ℂ (G × G)))
    (hb : ∀ (μ ν : L) (i j : Fin (d μ)) (k l : Fin (d ν)) (g h : G),
      b (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩) (g, h) =
        coeff d ρ μ i j g * coeff d ρ ν k l h),
    ∃ P : EuclideanSpace ℂ (G × G) →ₗ[ℂ] EuclideanSpace ℂ (G × G),
      P.IsSymmetricProjection ∧
      LinearMap.range P = Submodule.span ℂ
        (Set.image (fun p => b p) {p | p.1.1 = p.2.1}) ∧
      ∀ (μ ν : L) (i j : Fin (d μ)) (k l : Fin (d ν)), μ ≠ ν →
        P (b (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩)) = 0 := by
  sorry

end OMA.S_mo_311818
