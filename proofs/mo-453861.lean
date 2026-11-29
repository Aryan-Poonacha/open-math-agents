import OMAStatements.S_mo_453861
open MeasureTheory Set OMA.S_mo_453861

namespace OscExample

noncomputable def wave (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

theorem wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

noncomputable def integrand (l x y : ℝ) : ℂ := K l x y * wave (l*y)

noncomputable def weight (l t : ℝ) := ((1+l*|t|)^2)⁻¹

noncomputable def realPart (l x y : ℝ) : ℝ :=
  weight l (x-y) * Real.cos (l*(|x-y|-x+y))

theorem weight_cont {l : ℝ} (hl : 0 < l) : Continuous (weight l) := by
  unfold weight
  apply Continuous.inv₀ (by fun_prop)
  intro t
  positivity

theorem cont_int {l : ℝ} (hl : 0 < l) : Continuous (integrand l).uncurry := by
  have he : (integrand l).uncurry = fun z : ℝ × ℝ =>
      (weight l (z.1-z.2) : ℂ) * wave (l*|z.1-z.2|) * wave (l*z.2) := by
    funext z
    simp [integrand, K, weight, wave, Function.uncurry]
  rw [he]
  have hw := (weight_cont hl).comp (continuous_fst.sub continuous_snd : Continuous (fun z : ℝ × ℝ => z.1-z.2))
  unfold wave
  fun_prop

theorem cont_real {l : ℝ} (hl : 0 < l) (x : ℝ) : Continuous (realPart l x) :=
  ((weight_cont hl).comp (continuous_const.sub continuous_id)).mul (by fun_prop)

theorem phase_identity (l x y : ℝ) :
    (wave (-(l*x)) * integrand l x y).re = realPart l x y := by
  have he : wave (-(l*x)) * integrand l x y =
      (weight l (x-y) : ℂ) * wave (l*(|x-y|-x+y)) := by
    rw [show l*(|x-y|-x+y) = -(l*x) + (l*|x-y|+(l*y)) by ring, wave_add, wave_add]
    simp only [integrand, K, weight, Complex.ofReal_inv, wave]
    ring
  rw [he, Complex.re_ofReal_mul]
  exact congrArg _ (Complex.exp_ofReal_mul_I_re _)

theorem project {l : ℝ} (hl : 0 < l) (x : ℝ) :
    (∫ y in (0:ℝ)..1, realPart l x y) ≤ ‖∫ y in (0:ℝ)..1, integrand l x y‖ := by
  have hc : Continuous (fun y => wave (-(l*x)) * integrand l x y) :=
    continuous_const.mul ((cont_int hl).uncurry_left x)
  calc
    _ = ∫ y in (0:ℝ)..1, (wave (-(l*x)) * integrand l x y).re := by
      simp_rw [phase_identity]
    _ = (∫ y in (0:ℝ)..1, wave (-(l*x)) * integrand l x y).re :=
      Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable ..)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [norm_mul, wave_norm, one_mul] using
        Complex.re_le_norm (wave (-(l*x)) * ∫ y in (0:ℝ)..1, integrand l x y)

theorem real_left (l x y : ℝ) (hy : y ≤ x) : realPart l x y = weight l (y-x) := by
  unfold realPart weight
  rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonpos (sub_nonpos.mpr hy)]
  simp [neg_sub]

theorem real_right (l x y : ℝ) (hy : x ≤ y) :
    realPart l x y = weight l (y-x) * Real.cos (2*l*(y-x)) := by
  unfold realPart weight
  rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hy), neg_sub]
  congr 2
  ring

noncomputable def paired (l x y : ℝ) := weight l (y-x) * (1 + Real.cos (2*l*(y-x)))

theorem cont_pair {l : ℝ} (hl : 0 < l) (x : ℝ) : Continuous (paired l x) :=
  ((weight_cont hl).comp (continuous_id.sub continuous_const)).mul (by fun_prop)

theorem reflected {l : ℝ} (hl : 0 < l) {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) (3/4)) :
    (∫ y in x..1, paired l x y) ≤ ∫ y in (0:ℝ)..1, realPart l x y := by
  have hxi : x ≤ 1 := by linarith [hx.2]
  let f := realPart l x
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := (cont_real hl x).intervalIntegrable ..
  have hleft : 0 ≤ ∫ y in (0:ℝ)..2*x-1, f y := by
    apply intervalIntegral.integral_nonneg (by linarith [hx.1])
    intro y hy
    change 0 ≤ realPart l x y
    rw [real_left l x y (by linarith [hy.2])]
    unfold weight
    positivity
  have hrefl : (∫ y in x..1, f (2*x-y)) = ∫ y in 2*x-1..x, f y := by
    rw [intervalIntegral.integral_comp_sub_left]
    ring_nf
  have he : (∫ y in x..1, paired l x y) =
      (∫ y in 2*x-1..x, f y) + ∫ y in x..1, f y := by
    rw [← hrefl, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hxi] at hy
      change paired l x y = realPart l x (2*x-y) + realPart l x y
      rw [real_left l x _ (by linarith [hy.1]), real_right l x y hy.1]
      simp only [paired, weight, show 2*x-y-x = -(y-x) by ring, abs_neg]
      ring
    · exact ((cont_real hl x).comp (continuous_const.sub continuous_id)).intervalIntegrable ..
    · exact hfi _ _
  rw [he, intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
  have ha := intervalIntegral.integral_add_adjacent_intervals (hfi 0 (2*x-1)) (hfi (2*x-1) 1)
  linarith

theorem near_bound {l : ℝ} (hl : 1 < l) (x y : ℝ)
    (hy : y ∈ Icc x (x+1/(4*l))) : (16/25:ℝ) ≤ paired l x y := by
  have hl0 : 0 < l := by linarith
  have ht : 0 ≤ y-x := sub_nonneg.mpr hy.1
  have htop : (y-x)*(4*l) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by linarith [hy.2])
  have hc : 0 ≤ Real.cos (2*l*(y-x)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, mul_nonneg hl0.le ht],
      by nlinarith [Real.one_le_pi_div_two]⟩
  have hpos : 0 < 1 + l*(y-x) := by positivity
  have hup : 1+l*(y-x) ≤ 5/4 := by nlinarith
  have hs : (1+l*(y-x))^2 ≤ (5/4:ℝ)^2 := by gcongr
  have hw : (16/25:ℝ) ≤ weight l (y-x) := by
    unfold weight
    rw [abs_of_nonneg ht, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  unfold paired
  nlinarith [mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 16/25) hw) hc]

theorem inner_bound {l : ℝ} (hl : 1 < l) {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) (3/4)) :
    4/(25*l) ≤ ‖∫ y in (0:ℝ)..1, integrand l x y‖ := by
  have hl0 : 0 < l := by linarith
  have ha : (0:ℝ) ≤ 1/(4*l) := by positivity
  have hb : (1:ℝ)/(4*l) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hsmall := intervalIntegral.integral_mono_on (μ := volume) (show x ≤ x+1/(4*l) by linarith)
    (f := fun _ => (16/25:ℝ)) (g := paired l x) intervalIntegrable_const
    ((cont_pair hl0 x).intervalIntegrable ..) (near_bound hl x)
  have hlarge := intervalIntegral.integral_mono_interval (μ := volume) (f := paired l x)
    (le_refl x) (show x ≤ x+1/(4*l) by linarith) (show x+1/(4*l) ≤ 1 by linarith [hx.2])
    (Filter.Eventually.of_forall (fun y => by
      change 0 ≤ weight l (y-x) * (1+Real.cos _)
      apply mul_nonneg
      · unfold weight; positivity
      · linarith [Real.neg_one_le_cos (2*l*(y-x))]))
    ((cont_pair hl0 x).intervalIntegrable ..)
  apply le_trans _ ((hlarge.trans (reflected hl0 hx)).trans (project hl0 x))
  apply le_trans _ hsmall
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  apply le_of_eq
  ring

end OscExample

open OscExample

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨1/25, by norm_num, ?_⟩
  intro l hl
  have hl0 : 0 < l := by linarith
  refine ⟨fun y => wave (l*y), (show Continuous (fun y : ℝ => wave (l*y)) by unfold wave; fun_prop).measurable,
    fun y => (wave_norm _).le, ?_⟩
  let g := fun x => ‖∫ y in (0:ℝ)..1, integrand l x y‖
  have hc : Continuous g :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (cont_int hl0) 0 1).norm
  change (1/25:ℝ)/l ≤ ∫ x in (0:ℝ)..1, g x
  have hs := intervalIntegral.integral_mono_on (μ := volume) (show (1/2:ℝ) ≤ 3/4 by norm_num)
    (f := fun _ => 4/(25*l)) (g := g) intervalIntegrable_const (hc.intervalIntegrable ..)
    (fun _ hx => inner_bound hl hx)
  have ht := intervalIntegral.integral_mono_interval (μ := volume) (f := g)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 3/4 by norm_num) (show (3/4:ℝ) ≤ 1 by norm_num)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hc.intervalIntegrable ..)
  apply le_trans _ (hs.trans ht)
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  apply le_of_eq
  ring
