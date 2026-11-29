import Mathlib
/-!
# well-posedness of the transport equation
Source: https://mathoverflow.net/questions/118847
Credit: @Aryan-Poonacha
I would like to claim that this is a well posed problem on [0,T].
The author asks explicitly whether it is well posed in spatial L², identifies
continuous dependence as the missing property, and gives the terminal trace.
No separate decidable ask is omitted. No accepted answer on 2026-11-29 UTC.
The counterexample using smooth initial data is my own.
The unique characteristic solution uses continuous initial data on [0,1] and has terminal trace f 0.
Continuous dependence on the closed time interval uses the spatial L² distance uniformly in time.
-/
namespace OMA.S_mo_118847

open MeasureTheory
open scoped Interval

noncomputable def spatialL2 (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2)

noncomputable def solution (T : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (x * (T - t) / T)

theorem main : ∀ (T : ℝ), 0 < T →
    ¬ (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) →
          spatialL2 (fun x => g x - f x) < δ →
          ∀ t ∈ Set.Icc 0 T,
            spatialL2 (fun x => solution T g t x - solution T f t x) < ε) := by
  sorry

end OMA.S_mo_118847