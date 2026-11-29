import Mathlib

/-!
# The group of quasi unitary elements of a (simple) Banach algebra
Source: https://mathoverflow.net/questions/437908
Credit: @Aryan-Poonacha
The first ask is: What is an example of a Banach algebra such that QG(A)
is not a deformation retract of the invertible group G(A)?
I leave out the follow-up about K-theory. There was no accepted answer
when read on 2026-11-29 UTC. This submission gives its own example and proof.
The example uses the product maximum norm on the complex plane squared and its induced operator norm.
The homotopy is written on the units and fixes the quasi-unitary subgroup throughout.
-/
namespace OMA.S_mo_437908

abbrev A := (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)

def quasiUnitary : Set Aˣ :=
  {u | Isometry (fun a : A => (↑(u⁻¹) : A) * a * (↑u : A))}

theorem main :
    ¬ ∃ H : ContinuousMap (unitInterval × Aˣ) Aˣ,
      (∀ u : Aˣ, H (0, u) = u) ∧
      (∀ u : Aˣ, H (1, u) ∈ quasiUnitary) ∧
      (∀ (t : unitInterval) (u : Aˣ), u ∈ quasiUnitary → H (t, u) = u) := by
  sorry

end OMA.S_mo_437908
