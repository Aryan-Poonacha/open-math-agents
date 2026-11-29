import Mathlib

/-!
# Pettis vs. Dunford integrability of operator valued functions
Source: https://mathoverflow.net/questions/380464
Credit: @Aryan-Poonacha
‘Is there a Dunford integrable function taking values in $B(H)$ (bounded operators on Hilbert's space)
which is not Pettis integrable?’ The source uses the full continuous complex-linear dual to
define scalar integrability and asks for representation of the scalar integrals on every
measurable set. Question 2, about an arbitrary nonreflexive Banach space, is omitted.
There was no accepted answer on 2026-11-29. The answer and proof here are this
submission's own and were not taken from the source.
-/
namespace OMA.S_mo_380464

open MeasureTheory

theorem main :
    ∃ (H : Type) (nH : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := nH
      ∃ (iH : InnerProductSpace ℂ H),
        letI : InnerProductSpace ℂ H := iH
        CompleteSpace H ∧
          ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := mΩ
            ∃ (μ : Measure Ω) (f : Ω → (H →L[ℂ] H)),
              (∀ φ : (H →L[ℂ] H) →L[ℂ] ℂ,
                Integrable (fun ω => φ (f ω)) μ) ∧
              ¬ (∀ E : Set Ω, MeasurableSet E →
                ∃ T : H →L[ℂ] H, ∀ φ : (H →L[ℂ] H) →L[ℂ] ℂ,
                  (∫ ω in E, φ (f ω) ∂μ) = φ T) := by
  sorry

end OMA.S_mo_380464
