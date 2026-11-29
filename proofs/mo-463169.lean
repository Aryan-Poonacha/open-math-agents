import OMAStatements.S_mo_463169

open MeasureTheory

theorem mo463169_base (x : ℝ) :
    (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos x) ^ ((200 : ℝ) / 2) =
      (5 / 4 + Real.cos x) ^ 100 := by
  have h : ((200 : ℝ) / 2) = ((100 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]
  congr 1
  ring

theorem mo463169_f (p : ℝ) : OMA.S_mo_463169.f 200 (1 / 2) p =
    ∫ x in (-Real.pi)..Real.pi,
      (5 / 4 + Real.cos x) ^ 100 * |202 * Real.cos (x + p) - 100 * Real.cos p| := by
  unfold OMA.S_mo_463169.f
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [mo463169_base]
  norm_num

theorem mo463169_cont (p : ℝ) : Continuous (fun x : ℝ =>
    (5 / 4 + Real.cos x) ^ 100 * |202 * Real.cos (x + p) - 100 * Real.cos p|) := by
  fun_prop

theorem mo463169_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => (5 / 4 + Real.cos y) ^ 101)
    (101 * (5 / 4 + Real.cos x) ^ 100 * (-Real.sin x)) x := by
  have h := ((Real.hasDerivAt_cos x).const_add (5 / 4 : ℝ)).pow 101
  exact h.congr_deriv (by norm_num)

/-- The value at `p = π/2`. -/
theorem mo463169_upper :
    (∫ x in (-Real.pi)..Real.pi, (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|) ≤
      9 * (9 / 4 : ℝ) ^ 100 := by
  have hpi := Real.pi_pos
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|) volume a b :=
    fun a b => (mo463169_cont (Real.pi / 2)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 Real.pi)]
  -- on [0, π]
  have h1 : (∫ x in (0 : ℝ)..Real.pi, (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|) =
      -2 * (5 / 4 + Real.cos Real.pi) ^ 101 - -2 * (5 / 4 + Real.cos 0) ^ 101 := by
    have hc : Set.EqOn (fun x : ℝ => (5 / 4 + Real.cos x) ^ 100 *
        |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|)
        (fun x : ℝ => -2 * (101 * (5 / 4 + Real.cos x) ^ 100 * (-Real.sin x)))
        (Set.uIcc 0 Real.pi) := by
      intro x hx
      rw [Set.uIcc_of_le hpi.le] at hx
      have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
      simp only [Real.cos_add_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero]
      rw [show (202 : ℝ) * -Real.sin x = -(202 * Real.sin x) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      ring
    rw [intervalIntegral.integral_congr hc]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (mo463169_deriv x).const_mul (-2))
      ((by fun_prop : Continuous (fun x : ℝ =>
        -2 * (101 * (5 / 4 + Real.cos x) ^ 100 * (-Real.sin x)))).intervalIntegrable _ _)
  -- on [-π, 0]
  have h2 : (∫ x in (-Real.pi)..(0 : ℝ), (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|) =
      2 * (5 / 4 + Real.cos 0) ^ 101 - 2 * (5 / 4 + Real.cos (-Real.pi)) ^ 101 := by
    have hc : Set.EqOn (fun x : ℝ => (5 / 4 + Real.cos x) ^ 100 *
        |202 * Real.cos (x + Real.pi / 2) - 100 * Real.cos (Real.pi / 2)|)
        (fun x : ℝ => 2 * (101 * (5 / 4 + Real.cos x) ^ 100 * (-Real.sin x)))
        (Set.uIcc (-Real.pi) 0) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hs : Real.sin x ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1
      simp only [Real.cos_add_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero]
      rw [abs_of_nonneg (by nlinarith)]
      ring
    rw [intervalIntegral.integral_congr hc]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (mo463169_deriv x).const_mul 2)
      ((by fun_prop : Continuous (fun x : ℝ =>
        2 * (101 * (5 / 4 + Real.cos x) ^ 100 * (-Real.sin x)))).intervalIntegrable _ _)
  rw [h1, h2, Real.cos_neg, Real.cos_pi, Real.cos_zero]
  have e1 : (5 / 4 + (-1) : ℝ) = 1 / 4 := by norm_num
  have e2 : (5 / 4 + 1 : ℝ) = 9 / 4 := by norm_num
  rw [e1, e2]
  have h3 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 101 := by positivity
  have h4 : (9 / 4 : ℝ) ^ 101 = 9 / 4 * (9 / 4 : ℝ) ^ 100 := by ring
  rw [h4]
  linarith

/-- A lower bound for the value at `p = 0`. -/
theorem mo463169_lower :
    20 * (449 / 200 : ℝ) ^ 100 ≤ ∫ x in (-Real.pi)..Real.pi, (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + 0) - 100 * Real.cos 0| := by
  have hpi := Real.pi_gt_three
  have hcont := mo463169_cont 0
  have hsub : (∫ x in (-(1 / 10 : ℝ))..(1 / 10), (5 / 4 + Real.cos x) ^ 100 *
      |202 * Real.cos (x + 0) - 100 * Real.cos 0|) ≤
      ∫ x in (-Real.pi)..Real.pi, (5 / 4 + Real.cos x) ^ 100 *
        |202 * Real.cos (x + 0) - 100 * Real.cos 0| :=
    intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
      (Filter.Eventually.of_forall (fun x => by positivity)) (hcont.intervalIntegrable _ _)
  have hconst : (∫ _x in (-(1 / 10 : ℝ))..(1 / 10), 100 * (449 / 200 : ℝ) ^ 100) ≤
      ∫ x in (-(1 / 10 : ℝ))..(1 / 10), (5 / 4 + Real.cos x) ^ 100 *
        |202 * Real.cos (x + 0) - 100 * Real.cos 0| := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) (fun x hx => ?_)
    have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith [hx.1, hx.2]
    have hcos : 199 / 200 ≤ Real.cos x := by
      have := Real.one_sub_sq_div_two_le_cos (x := x)
      linarith
    have hw : (449 / 200 : ℝ) ^ 100 ≤ (5 / 4 + Real.cos x) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 100
    have habs : (100 : ℝ) ≤ |202 * Real.cos (x + 0) - 100 * Real.cos 0| := by
      rw [add_zero, Real.cos_zero]
      exact le_trans (by linarith) (le_abs_self _)
    have hw0 : (0 : ℝ) ≤ (449 / 200 : ℝ) ^ 100 := by positivity
    calc 100 * (449 / 200 : ℝ) ^ 100 = (449 / 200 : ℝ) ^ 100 * 100 := by ring
      _ ≤ (5 / 4 + Real.cos x) ^ 100 * |202 * Real.cos (x + 0) - 100 * Real.cos 0| :=
        mul_le_mul hw habs (by norm_num) (le_trans hw0 hw)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  have e : (1 / 10 - -(1 / 10) : ℝ) * (100 * (449 / 200 : ℝ) ^ 100) =
      20 * (449 / 200 : ℝ) ^ 100 := by ring
  rw [e] at hconst
  exact hconst.trans hsub

theorem OMA.solution : type_of% @OMA.S_mo_463169.main := by
  intro h
  have h1 := h 200 (1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩ 0
  rw [mo463169_f 0, mo463169_f (Real.pi / 2)] at h1
  have hU := mo463169_upper
  have hL := mo463169_lower
  have hb : (1 : ℝ) + ((100 : ℕ) : ℝ) * (-(1 / 450)) ≤ (1 + -(1 / 450 : ℝ)) ^ 100 :=
    one_add_mul_le_pow (by norm_num) 100
  have e1 : (449 / 200 : ℝ) ^ 100 = (9 / 4 : ℝ) ^ 100 * (1 + -(1 / 450 : ℝ)) ^ 100 := by
    rw [← mul_pow]
    norm_num
  have hp : (0 : ℝ) < (9 / 4 : ℝ) ^ 100 := by positivity
  have h7 : (7 / 9 : ℝ) ≤ (1 + -(1 / 450 : ℝ)) ^ 100 := by
    have : (1 : ℝ) + ((100 : ℕ) : ℝ) * (-(1 / 450)) = 7 / 9 := by norm_num
    linarith
  have h8 : (9 / 4 : ℝ) ^ 100 * (7 / 9) ≤ (449 / 200 : ℝ) ^ 100 := by
    rw [e1]
    exact mul_le_mul_of_nonneg_left h7 hp.le
  linarith
