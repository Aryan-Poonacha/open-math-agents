import OMAStatements.S_mo_424669

namespace Angular
open OMA.S_mo_424669 MeasureTheory Filter Set Real Polynomial
open scoped Topology

noncomputable def Xval (l t : ℝ) := l + 2*Real.cos t
noncomputable def D (l t : ℝ) := 1+2*l*Real.cos t+l^2
noncomputable def S (n : ℕ) (t : ℝ) := Real.sin (n*t)
noncomputable def B (l : ℝ) (n : ℕ) (t : ℝ) := S (n+1) t+l*S n t
noncomputable def R (l : ℝ) (n : ℕ) (t : ℝ) := B l n t / D l t
noncomputable def J (l : ℝ) (n m : ℕ) := ∫ t in 0..π, R l n t * B l m t

theorem Dlow {l : ℝ} (hl : 0 < l) (t : ℝ) : (1-l)^2 ≤ D l t := by
  unfold D
  nlinarith [mul_nonneg hl.le (show 0 ≤ 1+Real.cos t by linarith [Real.neg_one_le_cos t])]
theorem Dpos {l : ℝ} (hl : 0 < l) (h1 : l < 1) (t : ℝ) : 0 < D l t :=
  (sq_pos_of_pos (sub_pos.mpr h1)).trans_le (Dlow hl t)
theorem contB (l : ℝ) (n : ℕ) : Continuous (B l n) := by unfold B S; fun_prop
theorem contR {l : ℝ} (hl : 0 < l) (h1 : l < 1) (n : ℕ) : Continuous (R l n) :=
  (contB l n).div (by unfold D; fun_prop) (fun t => (Dpos hl h1 t).ne')

theorem S_rec (n : ℕ) (t : ℝ) : S (n+2) t = 2*Real.cos t*S (n+1) t - S n t := by
  unfold S
  have e : ((n+2:ℕ):ℝ)*t = ((n+1:ℕ):ℝ)*t+t := by push_cast; ring
  have e' : (n:ℝ)*t = ((n+1:ℕ):ℝ)*t-t := by push_cast; ring
  conv_lhs => rw [e, Real.sin_add]
  conv_rhs => rhs; rw [e',Real.sin_sub]
  ring

theorem p_eval {l : ℝ} {p : ℕ → Polynomial ℝ} (p0 : p 0 = 1) (p1 : p 1 = Polynomial.X)
    (pr : ∀ n, p (n+2) = (Polynomial.X-Polynomial.C l)*p (n+1)-p n) (n : ℕ) (t : ℝ) :
    (p n).eval (Xval l t) * Real.sin t = B l n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p0,B,S]
  | one =>
    simp only [p1,Polynomial.eval_X,B,Xval]
    rw [S_rec 0]
    simp [S]; ring
  | more n hn hn' =>
    rw [pr]; simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    rw [sub_mul,mul_assoc,hn',hn]
    unfold B
    rw [S_rec (n+1),S_rec n]
    unfold Xval; ring

theorem R_rec {l : ℝ} (hl : 0 < l) (h1 : l < 1) (j : ℕ) (t : ℝ) :
    R l j t+l*R l (j+1) t = S (j+1) t := by
  unfold R B
  rw [S_rec j]
  field_simp [(Dpos hl h1 t).ne']
  unfold D; ring

theorem cos_int (j : ℤ) (hj : j ≠ 0) : (∫ t in 0..π, Real.cos (j*t)) = 0 := by
  have hr : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (j*t)/(j:ℝ)) (Real.cos (j*t)) t := by
    simpa [hr] using (((hasDerivAt_id t).const_mul (j:ℝ)).sin.div_const (j:ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun t _ => hd t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [Real.sin_int_mul_pi]

theorem s_orth {j m : ℕ} (h : m < j) : (∫ t in 0..π, S j t*S m t) = 0 := by
  have eq (t : ℝ) : S j t*S m t = (1/2:ℝ)*(Real.cos (((j:ℤ)-m)*t) - Real.cos (((j:ℤ)+m)*t)) := by
    unfold S
    push_cast
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · have ha := cos_int ((j:ℤ)-m) (by omega)
    have hb := cos_int ((j:ℤ)+m) (by omega)
    push_cast at ha hb ⊢
    rw [ha,hb]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem rec_int {l : ℝ} (hl : 0 < l) (h1 : l < 1) (j m : ℕ) :
    J l j m + l*J l (j+1) m = ∫ t in 0..π, S (j+1) t*B l m t := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp
    rw [←mul_assoc,←add_mul,R_rec hl h1]
  · exact ((contR hl h1 _).mul (contB _ _)).intervalIntegrable ..
  · exact (continuous_const.mul ((contR hl h1 _).mul (contB _ _))).intervalIntegrable ..

theorem Bbound {l : ℝ} (hl : 0 < l) (n : ℕ) (t : ℝ) : |B l n t| ≤ 1+l := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos hl]
  apply add_le_add (Real.abs_sin_le_one _)
  simpa [S] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((n:ℝ)*t)) hl.le

theorem Jbound {l : ℝ} (hl : 0 < l) (h1 : l < 1) (j m : ℕ) :
    |J l j m| ≤ ((1+l)/(1-l)^2*(1+l))*π := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
    (f := fun t => R l j t*B l m t) (C := (1+l)/(1-l)^2*(1+l)) (by
      intro t _
      simp only [Real.norm_eq_abs,abs_mul,R,abs_div,abs_of_pos (Dpos hl h1 t)]
      exact mul_le_mul (div_le_div₀ (by linarith) (Bbound hl j t) (sq_pos_of_pos (sub_pos.mpr h1)) (Dlow hl t))
        (Bbound hl m t) (abs_nonneg _) (by positivity))
  simpa [J,Real.norm_eq_abs,abs_of_pos Real.pi_pos] using hh

theorem Jzero {l : ℝ} (hl : 0 < l) (h1 : l < 1) {j m : ℕ} (hjm : m < j) : J l j m = 0 := by
  have step {i : ℕ} (h : m < i) : J l i m = -l*J l (i+1) m := by
    have he := rec_int hl h1 i m
    have eq (t : ℝ) : S (i+1) t*B l m t = S (i+1) t*S (m+1) t + l*(S (i+1) t*S m t) := by unfold B; ring
    simp_rw [eq] at he
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, s_orth (by omega),s_orth (by omega)] at he
    · linarith
    all_goals apply Continuous.intervalIntegrable; unfold S; fun_prop
  have iter (k : ℕ) : J l j m = (-l)^k * J l (j+k) m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,←Nat.add_assoc,←step (show m < j+k by omega)]
      exact ih
  have hb (k : ℕ) : |J l j m| ≤ l^k * (((1+l)/(1-l)^2*(1+l))*π) := by
    rw [iter k,abs_mul,abs_pow,abs_neg,abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (Jbound hl h1 ..) (pow_nonneg hl.le _)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le h1).mul_const (((1+l)/(1-l)^2*(1+l))*π)
  have := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := |J l j m|)) hlim hb
  simpa using this

theorem Jmass {l : ℝ} (hl : 0 < l) (h1 : l < 1) : J l 0 0 = π/2 := by
  have h := rec_int hl h1 0 0
  simp only [Jzero hl h1 (show 0 < 1 by decide),mul_zero,add_zero] at h
  simpa [B,S,←sq,integral_sin_sq] using h

noncomputable def density (l t : ℝ) := 2*(Real.sin t)^2/(π*D l t)

theorem integrate {l : ℝ} (hl : 0 < l) (h1 : l < 1) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂mu l) = ∫ t in 0..π, density l t*f (Xval l t) := by
  have hX : Continuous (Xval l) := by unfold Xval; fun_prop
  have hd : Continuous (density l) := by
    apply Continuous.div (by fun_prop) (by unfold D; fun_prop)
    exact fun t => mul_ne_zero Real.pi_ne_zero (Dpos hl h1 t).ne'
  have hn (t : ℝ) : 0 ≤ density l t := div_nonneg (by positivity) (mul_pos Real.pi_pos (Dpos hl h1 t)).le
  change (∫ x, f x ∂Measure.map (Xval l) ((volume.restrict (Icc 0 π)).withDensity (fun t => ENNReal.ofReal (density l t)))) = _
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by exact hd.measurable.ennreal_ofReal)
      (by filter_upwards with t; exact ENNReal.ofReal_lt_top)]
  change (∫ t in Icc 0 π, (ENNReal.ofReal (density l t)).toReal • f (Xval l t)) = _
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]

theorem inner_formula {l : ℝ} (hl : 0 < l) (h1 : l < 1) {p : ℕ → Polynomial ℝ}
    (p0 : p 0 = 1) (p1 : p 1 = Polynomial.X)
    (pr : ∀ n, p (n+2) = (Polynomial.X-Polynomial.C l)*p (n+1)-p n) (n m : ℕ) :
    (∫ x, (p n).eval x*(p m).eval x ∂mu l) = (2/π)*J l n m := by
  rw [integrate hl h1 (fun x => (p n).eval x*(p m).eval x) ((p n).continuous.mul (p m).continuous), J, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold density R
  rw [←p_eval p0 p1 pr n t,←p_eval p0 p1 pr m t]
  ring

end Angular
open OMA.S_mo_424669 Angular Real Polynomial MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_424669.main := by
  intro l hl h1 p p0 p1 pr
  have form := inner_formula hl h1 p0 p1 pr
  have prob : IsProbabilityMeasure (mu l) := by
    apply isProbabilityMeasure_iff_real.mpr
    have h := form 0 0
    rw [Jmass hl h1] at h
    simpa [p0,integral_const,Real.pi_ne_zero] using h
  refine ⟨prob, ?_, ?_⟩
  · intro n
    have hc := (p n).continuous
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc (l-2) (l+2)))
    apply MemLp.of_bound hc.aestronglyMeasurable C
    unfold mu
    apply (ae_map_iff (by fun_prop) (measurableSet_le hc.norm.measurable measurable_const)).mpr
    filter_upwards with t
    apply hC
    exact ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩
  · intro n m hnm
    rcases lt_or_gt_of_ne hnm with h|h
    · rw [show (fun x => (p n).eval x*(p m).eval x) = (fun x => (p m).eval x*(p n).eval x) from
        funext fun _ => mul_comm .., form, Jzero hl h1 h,mul_zero]
    · rw [form,Jzero hl h1 h,mul_zero]
