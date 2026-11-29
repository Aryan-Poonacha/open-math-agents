import OMAStatements.S_mo_118847

open OMA.S_mo_118847 MeasureTheory
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_118847.main := by
  intro T hT dep
  obtain ⟨δ, hδ, hu⟩ := dep (fun _ => 0) continuousOn_const (1/2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ^2)
  let f (x : ℝ) := (1-x)^n
  have hc : ContinuousOn f (Set.Icc 0 1) := (continuous_const.sub continuous_id).pow n |>.continuousOn
  have hI : (∫ x in (0:ℝ)..1, (f x - 0)^2) = 1 / ((n:ℝ)*2+1) := by
    simp only [f, sub_zero, ← pow_mul]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(n*2)) 1]
    simp [integral_pow]
  have hsmall : spatialL2 (fun x => f x - 0) < δ := by
    rw [spatialL2, hI, Real.sqrt_lt' hδ, one_div_lt (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterminal := hu f hc hsmall T ⟨hT.le, le_rfl⟩
  norm_num [spatialL2, OMA.S_mo_118847.solution, f] at hterminal
