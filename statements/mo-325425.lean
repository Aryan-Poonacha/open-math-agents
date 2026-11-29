import Mathlib

/-!
# Is there a T3½ category analogue of the density topology?

Source: https://mathoverflow.net/questions/325425
Credit: @Aryan-Poonacha

The question asks ‘Is there a topology $\mathscr{T}$ on $\mathbb{R}$ which is:
Hausdorff and completely regular (T3½),
connected,
translation-invariant (in the sense that the $x\mapsto x+y$ are homeomorphisms),
finer than the usual (Euclidean) topology on $\mathbb{R}$,
such that the regular-open sets for $\mathscr{T}$ (= sets equal to the interior of their closure) are Borel for the usual topology, and
such that the nowhere-dense sets for $\mathscr{T}$ (= sets whose closure has empty interior) are closed for $\mathscr{T}$ and are exactly the meager sets for the usual topology.’
Meagerness and Borel measurability refer to the Euclidean topology. The note inviting variations on the requirements is left out.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_325425

abbrev usual : TopologicalSpace ℝ := inferInstance

theorem main :
    ∃ t : TopologicalSpace ℝ,
      @T2Space ℝ t ∧ @CompletelyRegularSpace ℝ t ∧ @ConnectedSpace ℝ t ∧
      (∀ y : ℝ, ∃ e : @Homeomorph ℝ ℝ t t, ∀ x : ℝ, e x = x + y) ∧
      (∀ u : Set ℝ, @IsOpen ℝ usual u → t.IsOpen u) ∧
      (∀ u : Set ℝ, @interior ℝ t (@closure ℝ t u) = u → MeasurableSet u) ∧
      (∀ s : Set ℝ,
        (@IsNowhereDense ℝ t s → @IsClosed ℝ t s) ∧
        (@IsNowhereDense ℝ t s ↔ @IsMeagre ℝ usual s)) := by
  sorry

end OMA.S_mo_325425
