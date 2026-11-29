import OMAStatements.S_mo_291092

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_291092.main := by
  intro Ω m μ _ F X _ _ _ T hT hX t
  dsimp only
  let Y := fun ω => X (T ω) ω
  let A := {ω | t ≤ T ω}
  let S := hT.min_const t
  have hset : A = {ω | min (T ω : WithTop ℝ≥0∞) (↑t) = ↑t} := by
    ext ω
    simp [A, min_eq_right_iff]
  have hA : MeasurableSet[S.measurableSpace] A := by
    rw [hset]
    exact S.measurableSet_eq' t
  have hloc : condExp S.measurableSpace μ Y =ᵐ[μ.restrict A] condExp (F t) μ Y := by
    rw [hset]
    exact condExp_stopping_time_ae_eq_restrict_eq S t
  have hmask := (ae_eq_restrict_iff_indicator_ae_eq (S.measurableSpace_le _ hA)).mp hloc
  filter_upwards [(condExp_indicator hX hA).trans hmask] with ω hω
  exact congrArg (_ + ·) hω
