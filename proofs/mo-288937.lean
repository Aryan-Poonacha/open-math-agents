import OMAStatements.S_mo_288937

open Filter Topology MeasureTheory Set

namespace OMA.P_mo_288937

theorem sub_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 :=
  fun _ hy => lt_of_lt_of_le (lt_min ha hb) hy.1

theorem ii {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} (hφ : ContinuousOn φ (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable φ volume a b :=
  (hφ.mono (sub_Ioi ha hb)).intervalIntegrable

theorem ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} (hφ : ContinuousOn φ (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (1 : ℝ)..u, φ t) (φ x) x :=
  intervalIntegral.integral_hasDerivAt_right (ii hφ one_pos hx)
    (hφ.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hφ.continuousAt (Ioi_mem_nhds hx))

theorem key (f : ℝ → ℝ) (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : 0 < a)
    (hc : ContinuousOn f (Ioi 0))
    (hinf : Tendsto (fun x : ℝ => f x / x ^ (-(1 / 2 : ℝ) + a)) atTop (𝓝 1)) (w : ℂ)
    (hJ : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R,
      (f x : ℂ) * Complex.exp (s * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ))) atTop (𝓝 w)) :
    False := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = fun x => ∫ t in (1 : ℝ)..x, f t ^ 2 := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℂ, h = fun x => (f x : ℂ) * Complex.exp (s * (F x : ℂ)) :=
    ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ → ℂ, J = fun R => ∫ x in (1 : ℝ)..R, h x := ⟨_, rfl⟩
  have hJ' : Tendsto J atTop (𝓝 w) := by
    rw [hJdef, hhdef, hFdef]
    exact hJ
  have hc2 : ContinuousOn (fun t => f t ^ 2) (Ioi 0) := hc.pow 2
  have hF : ∀ x, 0 < x → HasDerivAt F (f x ^ 2) x := by
    intro x hx
    rw [hFdef]
    exact ftc hc2 hx
  have hFc : ContinuousOn F (Ioi 0) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hF0 : ∀ x, 1 ≤ x → 0 ≤ F x := by
    intro x hx
    rw [hFdef]
    exact intervalIntegral.integral_nonneg hx fun u _ => sq_nonneg _
  have hfC : ContinuousOn (fun x => (f x : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn hc
  have hFC : ContinuousOn (fun x => (F x : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn hFc
  have hhc : ContinuousOn h (Ioi 0) := by
    rw [hhdef]
    exact hfC.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hFC))
  have hJd : ∀ x, 0 < x → HasDerivAt J (h x) x := by
    intro x hx
    rw [hJdef]
    exact ftc hhc hx
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ → ℂ, m = fun x => Complex.exp (-s * (F x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨m', hm'def⟩ : ∃ m' : ℝ → ℂ,
      m' = fun x => Complex.exp (-s * (F x : ℂ)) * (-s * ((f x ^ 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hmd : ∀ x, 0 < x → HasDerivAt m (m' x) x := by
    intro x hx
    rw [hmdef, hm'def]
    exact (((hF x hx).ofReal_comp).const_mul (-s)).cexp
  have hm'c : ContinuousOn m' (Ioi 0) := by
    rw [hm'def]
    exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hFC)).mul
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc2))
  have hmh : ∀ x, m x * h x = (f x : ℂ) := by
    intro x
    rw [hmdef, hhdef]
    show Complex.exp (-s * (F x : ℂ)) * ((f x : ℂ) * Complex.exp (s * (F x : ℂ))) = (f x : ℂ)
    rw [mul_left_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hmn : ∀ x, ‖m x‖ = Real.exp (-s.re * F x) := by
    intro x
    rw [hmdef]
    show ‖Complex.exp (-s * (F x : ℂ))‖ = _
    rw [Complex.norm_exp]
    congr 1
    simp
  -- real comparison function
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun x => Real.exp (-s.re * F x) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ → ℝ, q = fun x => Real.exp (-s.re * F x) * (-s.re * f x ^ 2) :=
    ⟨_, rfl⟩
  have hgd : ∀ x, 0 < x → HasDerivAt g (q x) x := by
    intro x hx
    rw [hgdef, hqdef]
    exact ((hF x hx).const_mul (-s.re)).exp
  have hqc : ContinuousOn q (Ioi 0) := by
    rw [hqdef]
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hFc)).mul
      (continuousOn_const.mul hc2)
  have hm'n : ∀ x, ‖m' x‖ = (‖s‖ / s.re) * (-q x) := by
    intro x
    have h1 := hmn x
    rw [hmdef] at h1
    rw [hm'def, hqdef]
    show ‖Complex.exp (-s * (F x : ℂ)) * (-s * ((f x ^ 2 : ℝ) : ℂ))‖ = _
    rw [norm_mul, h1, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    field_simp
  -- eventual bounds
  have e1 : ∀ᶠ x : ℝ in atTop, 1 / 2 < f x / x ^ (-(1 / 2 : ℝ) + a) :=
    hinf.eventually (lt_mem_nhds (by norm_num))
  have e2 : ∀ᶠ R : ℝ in atTop, ‖J R‖ < ‖w‖ + 1 :=
    hJ'.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R1, hR1⟩ := (e1.and e2).exists_forall_of_atTop
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = max R1 1 := ⟨_, rfl⟩
  have hR01 : 1 ≤ R0 := by rw [hR0]; exact le_max_right _ _
  have hR0R1 : R1 ≤ R0 := by rw [hR0]; exact le_max_left _ _
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ‖w‖ + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hJB : ∀ x, R0 ≤ x → ‖J x‖ ≤ B := by
    intro x hx
    rw [hBdef]
    exact (hR1 x (hR0R1.trans hx)).2.le
  have hflow : ∀ x, R0 ≤ x → 1 / 2 * x⁻¹ ≤ f x := by
    intro x hx
    have hx1 : 1 ≤ x := hR01.trans hx
    have hx0 : 0 < x := by linarith
    have h1 := (hR1 x (hR0R1.trans hx)).1
    have h2 : 0 < x ^ (-(1 / 2 : ℝ) + a) := Real.rpow_pos_of_pos hx0 _
    rw [lt_div_iff₀ h2] at h1
    have h3 : x ^ (-1 : ℝ) ≤ x ^ (-(1 / 2 : ℝ) + a) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_neg_one] at h3
    nlinarith
  -- the upper bound
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * B + B * (‖s‖ / s.re) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hCdef]; positivity
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = R0 * Real.exp (2 * C + 2) := ⟨_, rfl⟩
  have hR00 : 0 < R0 := by linarith
  have hRR : R0 ≤ R := by
    rw [hRdef]
    have h1 : 1 ≤ Real.exp (2 * C + 2) := Real.one_le_exp (by linarith)
    nlinarith
  have hRpos : 0 < R := by linarith
  have hsub : ∀ x ∈ uIcc R0 R, 0 < x := fun x hx => sub_Ioi hR00 hRpos hx
  have hgle : ∀ x, 1 ≤ x → g x ≤ 1 := by
    intro x hx
    rw [hgdef]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hF0 x hx])
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    rw [hgdef]
    exact (Real.exp_pos _).le
  have hmg : ∀ x, ‖m x‖ = g x := by
    intro x
    rw [hmn, hgdef]
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := R0) (b := R)
    (fun x hx => hmd x (hsub x hx)) (fun x hx => hJd x (hsub x hx))
    (ii hm'c hR00 hRpos) (ii hhc hR00 hRpos)
  simp only [hmh] at parts
  rw [intervalIntegral.integral_ofReal] at parts
  have hq : ∫ x in R0..R, q x = g R - g R0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hgd x (hsub x hx))
      (ii hqc hR00 hRpos)
  have hb3 : ‖∫ x in R0..R, m' x * J x‖ ≤ ∫ x in R0..R, B * (‖s‖ / s.re) * (-q x) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hRR (Eventually.of_forall fun x hx => ?_)
      (((ii hqc hR00 hRpos).neg).const_mul _)
    rw [norm_mul, hm'n]
    have h1 : 0 ≤ ‖s‖ / s.re * -q x := by
      rw [← hm'n]
      exact norm_nonneg _
    calc ‖s‖ / s.re * -q x * ‖J x‖ ≤ ‖s‖ / s.re * -q x * B :=
          mul_le_mul_of_nonneg_left (hJB x hx.1.le) h1
      _ = B * (‖s‖ / s.re) * -q x := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hq] at hb3
  have hup : ∫ x in R0..R, f x ≤ C := by
    have h1 : ((∫ x in R0..R, f x : ℝ) : ℂ) = m R * J R - m R0 * J R0 - ∫ x in R0..R, m' x * J x :=
      parts
    have h2 : ‖((∫ x in R0..R, f x : ℝ) : ℂ)‖ ≤ ‖m R * J R‖ + ‖m R0 * J R0‖ +
        ‖∫ x in R0..R, m' x * J x‖ := by
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [Complex.norm_real, norm_mul, norm_mul, hmg, hmg] at h2
    have h3 := le_abs_self (∫ x in R0..R, f x)
    rw [← Real.norm_eq_abs] at h3
    have h4 : g R * ‖J R‖ ≤ B := by
      nlinarith [hgle R (hR01.trans hRR), hg0 R, hJB R hRR, norm_nonneg (J R)]
    have h5 : g R0 * ‖J R0‖ ≤ B := by
      nlinarith [hgle R0 hR01, hg0 R0, hJB R0 le_rfl, norm_nonneg (J R0)]
    have h6 : B * (‖s‖ / s.re) * -(g R - g R0) ≤ B * (‖s‖ / s.re) := by
      have h7 : 0 ≤ B * (‖s‖ / s.re) := by positivity
      nlinarith [hgle R0 hR01, hg0 R]
    rw [hCdef]
    linarith
  have hlow : (1 / 2 : ℝ) * (2 * C + 2) ≤ ∫ x in R0..R, f x := by
    have h1 : ∫ x in R0..R, (1 / 2 : ℝ) * x⁻¹ = 1 / 2 * (2 * C + 2) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hR00 hRpos, hRdef,
        mul_div_cancel_left₀ _ hR00.ne', Real.log_exp]
    rw [← h1]
    refine intervalIntegral.integral_mono_on hRR ?_ (ii hc hR00 hRpos) fun x hx => hflow x hx.1
    exact ii (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => ne_of_gt hx)) hR00 hRpos
  linarith

end OMA.P_mo_288937

open OMA.P_mo_288937 in
theorem OMA.solution : type_of% @OMA.S_mo_288937.main := by
  rintro ⟨f, a, ha, _, hsm, _, hinf, hall⟩
  obtain ⟨z, _, hz⟩ := hall ((1 / 4 : ℝ) : ℂ) (by norm_num) (by norm_num)
  exact key f ((1 / 4 : ℝ) : ℂ) a (by norm_num) ha ((hsm 0).continuousOn) hinf (-z) hz
