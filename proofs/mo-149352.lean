import OMAStatements.S_mo_149352

open MeasureTheory OMA.S_mo_149352

theorem sharp_one {n : ℕ} (x : Fin n → ℝ) : sharpMaximal (fun _ : Fin n → ℝ => (1 : ℝ)) x = 0 := by
  unfold sharpMaximal
  refine le_antisymm ?_ zero_le
  refine iSup_le fun c => iSup_le fun r => iSup_le fun hr => iSup_le fun _ => ?_
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hne : NeZero (volume.restrict (Metric.ball c r)) :=
    ⟨fun h => (Metric.measure_ball_pos volume c hr).ne' (Measure.restrict_eq_zero.mp h)⟩
  rw [average_const]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_149352.main := by
  intro n hn p hp
  refine ⟨fun _ => 1, locallyIntegrable_const 1, ?_, ?_⟩
  · simp only [sharp_one]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
    simp
  · rw [memLp_const_iff (by simp; linarith) ENNReal.ofReal_ne_top]
    have huniv : (volume : Measure (Fin n → ℝ)) Set.univ = ⊤ := by
      rw [volume_pi, Measure.pi_univ]
      simp [ENNReal.top_pow (show n ≠ 0 by omega)]
    rw [huniv]
    simp
