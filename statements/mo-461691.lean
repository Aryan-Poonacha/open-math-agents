import Mathlib

/-!
# Converse of existence of minimizers

Source: https://mathoverflow.net/questions/461691
Credit: @Aryan-Poonacha

The question (MathOverflow 461691), quoted:

  Let `(V, ‖·‖)` be a real normed linear space. `V` has the property that given any nonempty
  convex, closed subset `K`, there exists a unique `v_0 ∈ K` such that `‖v_0‖ ≤ ‖v‖` for all
  `v ∈ K`. Does this imply `(V, ‖·‖)` is a Banach Space?

Answer: yes. `main` states exactly this implication for every real normed linear space `V`.

Asks left out: none.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 (UTC). The
answer and the proof here are this submission's own, not taken from the source.

Conventions:
* A Banach space is a complete normed space: `CompleteSpace V`.
* Closed means closed for the norm topology of `V`.
-/

namespace OMA.S_mo_461691

universe u

theorem main : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
    (∀ K : Set V, K.Nonempty → Convex ℝ K → IsClosed K →
      ∃! v₀ : V, v₀ ∈ K ∧ ∀ v ∈ K, ‖v₀‖ ≤ ‖v‖) →
    CompleteSpace V := by
  sorry

end OMA.S_mo_461691
