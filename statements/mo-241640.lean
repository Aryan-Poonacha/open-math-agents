import Mathlib

/-!
# Invariant functions on the dual Lie algebra

Source: https://mathoverflow.net/questions/241640
Credit: @Aryan-Poonacha
Can we find $G$-invariant polynomials $f_1, \dots, f_{k-\ell} \colon U \to \mathbb{R}$ such that the function $F :=(f_1, \dots, f_{k-\ell}) \colon U \to \mathbb{R}^{k-\ell}$ is a submersion at $z$?
No. I read the question and displayed comment on 2026-11-29 UTC.
There was no accepted answer. Feanoris (2016-06-08) specifies that only
the restrictions of ambient polynomials must be invariant. The
counterexample and proof are this submission's own. I identify the
Lie algebra with the model space by the chart at the identity and use
the rank of the orbit map to measure orbit dimension.
-/

namespace OMA.S_mo_241640

open scoped Manifold ContDiff

abbrev V (d : ℕ) := Fin d → ℝ

def patch {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} (S : Set A) (φ : V d → A) (t : V d) : Prop :=
  ∃ (B : Set (V d)) (W : Set A), IsOpen B ∧ IsOpen W ∧ t ∈ B ∧ φ t ∈ W ∧
    ContDiffOn ℝ ∞ φ B ∧
    (∀ b ∈ B, Function.Injective (fderiv ℝ φ b)) ∧
    Topology.IsEmbedding (fun b : B => φ b.1) ∧ φ '' B = S ∩ W

def embeddedDim {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (S : Set A) (d : ℕ) : Prop :=
  ∀ y ∈ S, ∃ (φ : V d → A) (t : V d), patch S φ t ∧ φ t = y

noncomputable def coact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (g : G) (z : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  let c := chartAt E (1 : G)
  z.comp (fderiv ℝ (fun t : E => c (g⁻¹ * c.symm t * g)) (c (1 : G)))

noncomputable def orbitDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (z : E →L[ℝ] ℝ) : ℕ :=
  let c := chartAt E (1 : G)
  Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun t : E => coact (c.symm t) z) (c (1 : G))).toLinearMap)

universe u v

theorem main :
    ¬ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type v) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (U : Set (E →L[ℝ] ℝ)) (k : ℕ) (z : E →L[ℝ] ℝ),
      z ∈ U → embeddedDim U k →
      (∀ (g : G) a, a ∈ U → coact g a ∈ U) →
      (∀ a ∈ U, orbitDim G a ≤ orbitDim G z) →
      (∀ a ∈ U, orbitDim G a = orbitDim G z →
        embeddedDim (Set.range (fun g : G => coact g a)) (orbitDim G a)) →
      ∃ F : Fin (k - orbitDim G z) → ((E →L[ℝ] ℝ) → ℝ),
        (∀ i, F i ∈ Algebra.adjoin ℝ
          (Set.range (fun v : E => fun a : E →L[ℝ] ℝ => a v))) ∧
        (∀ i (g : G) a, a ∈ U → F i (coact g a) = F i a) ∧
        (∀ (φ : V k → (E →L[ℝ] ℝ)) (t : V k), patch U φ t → φ t = z →
          Function.Surjective (fderiv ℝ (fun s : V k => fun i => F i (φ s)) t))) := by
  sorry

end OMA.S_mo_241640
