import OMAStatements.S_mo_455023
open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace OMA.S_mo_455023
noncomputable section

private def capF (x : ℝ) := x/(1+x)

private theorem cap_mono : MonotoneOn capF (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  exact (div_le_div_iff₀ (by linarith : 0 < 1+x) (by linarith : 0 < 1+y)).mpr (by nlinarith)

private theorem cap_smooth : ContDiffOn ℝ 1 capF (Ici 0) :=
  contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) (by intro x hx; change 0 ≤ x at hx; dsimp; linarith)

private theorem cap_lip : LipschitzOnWith 1 capF (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,capF]
  have hprod : 1 ≤ (1+x)*(1+y) := by nlinarith [mul_nonneg hx hy]
  rw [show x/(1+x)-y/(1+y) = (x-y)/((1+x)*(1+y)) by field_simp; ring,abs_div,
    abs_of_pos (by linarith : 0 < (1+x)*(1+y))]
  exact div_le_self (abs_nonneg _) hprod

private def pulse (s t a : ℝ) : ℝ → ℝ := (Ioc s t).indicator (fun _ => a)
private def signal (a b : ℝ) (x : ℝ) :=
  pulse 0 (1/2) a x + pulse (1/2) 1 b x + pulse 1 (3/2) a x

private theorem pulse_int (s t a : ℝ) : Integrable (pulse s t a) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc

private theorem sig_int (a b : ℝ) : Integrable (signal a b) :=
  ((pulse_int 0 (1/2) a).add (pulse_int (1/2) 1 b)).add (pulse_int 1 (3/2) a)

private theorem sig_nonneg (x : ℝ) : 0 ≤ signal 1 4 x := by
  simp only [signal,pulse,indicator_apply]
  split_ifs <;> norm_num

private theorem cap_sig (x : ℝ) : capF (signal 1 4 x) = signal (1/2) (4/5) x := by
  simp only [signal,pulse,indicator_apply,mem_Ioc,capF]
  split_ifs <;> norm_num <;> grind

private def freq : ℂ := -(2*Real.pi*I)
private theorem freq_ne : freq ≠ 0 := by
  dsimp [freq]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

private theorem weighted_pulse (s t a : ℝ) :
    (fun x : ℝ => cexp (freq*x)*(pulse s t a x : ℂ)) =
      (Ioc s t).indicator (fun x : ℝ => cexp (freq*x)*(a : ℂ)) := by
  funext x
  simp only [pulse,indicator_apply]; split_ifs <;> simp

private theorem weighted_int (s t a : ℝ) :
    Integrable (fun x : ℝ => cexp (freq*x)*(pulse s t a x : ℂ)) := by
  rw [weighted_pulse,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun x : ℝ => cexp (freq*x)*(a : ℂ)) by fun_prop).integrableOn_Ioc

private theorem integral_pulse (s t a : ℝ) (hst : s ≤ t) :
    (∫ x : ℝ, cexp (freq*x)*(pulse s t a x : ℂ)) =
      (cexp (freq*t)-cexp (freq*s))/freq*(a : ℂ) := by
  rw [show (fun x : ℝ => cexp (freq*x)*(pulse s t a x : ℂ)) = _ from weighted_pulse s t a,
    integral_indicator measurableSet_Ioc,integral_mul_const,← intervalIntegral.integral_of_le hst,
    integral_exp_mul_complex freq_ne]

private theorem integral_signal (a b : ℝ) :
    (∫ x : ℝ, cexp (freq*x)*(signal a b x : ℂ)) = (-2/freq)*(2*(a : ℂ)-(b : ℂ)) := by
  have h1 : cexp freq = 1 := by simp [freq,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  have hh : cexp (freq*((1/2 : ℝ) : ℂ)) = -1 := by
    rw [show freq*((1/2 : ℝ) : ℂ) = -(Real.pi*I) by dsimp [freq]; push_cast; ring]
    simp [Complex.exp_neg,Complex.exp_pi_mul_I]
  have h3 : cexp (freq*((3/2 : ℝ) : ℂ)) = -1 := by
    rw [show freq*((3/2 : ℝ) : ℂ) = freq + freq*((1/2 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add,h1,hh,one_mul]
  simp only [signal,Complex.ofReal_add,mul_add]
  have hfirst : Integrable (fun x : ℝ => cexp (freq*x)*(pulse 0 (1/2) a x : ℂ) + cexp (freq*x)*(pulse (1/2) 1 b x : ℂ)) :=
    (weighted_int _ _ _).add (weighted_int _ _ _)
  rw [integral_add hfirst (weighted_int 1 (3/2) a),
    integral_add (weighted_int _ _ _) (weighted_int _ _ _),
    integral_pulse _ _ _ (by norm_num),integral_pulse _ _ _ (by norm_num),
    integral_pulse _ _ _ (by norm_num),hh,h3]
  simp [h1]; ring

end
end OMA.S_mo_455023

open OMA.S_mo_455023 in
theorem OMA.solution : type_of% @OMA.S_mo_455023.main := by
  intro claim
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := volume_preserving_funUnique (Fin 1) ℝ
  let u := fun x : Fin 1 → ℝ => signal 1 4 (e x)
  have hi (a b : ℝ) : Integrable (fun x => signal a b (e x)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (sig_int a b)
  have h := claim 1 capF cap_mono cap_smooth ⟨1,cap_lip⟩ (by norm_num [capF])
    (fun t ht => div_nonneg ht (by linarith)) u (hi 1 4) (fun x => sig_nonneg _)
    (by simpa only [u,cap_sig] using hi (1/2) (4/5)) (fun _ => 1)
  have hft (a b : ℝ) :
      (∫ x : Fin 1 → ℝ, cexp (freq*(e x : ℝ))*(signal a b (e x) : ℂ)) =
        (-2/freq)*(2*(a : ℂ)-(b : ℂ)) :=
    (he.integral_comp' (fun x : ℝ => cexp (freq*x)*(signal a b x : ℂ))).trans (integral_signal a b)
  simp only [Fin.sum_univ_one,mul_one,u,cap_sig] at h
  change 0 ≤ (conj (∫ x : Fin 1 → ℝ, cexp (freq*(e x : ℝ))*(signal 1 4 (e x) : ℂ)) *
    (∫ x : Fin 1 → ℝ, cexp (freq*(e x : ℝ))*(signal (1/2) (4/5) (e x) : ℂ))).re at h
  rw [hft,hft] at h
  let z : ℂ := -2/freq
  have hz : z ≠ 0 := div_ne_zero (by norm_num) freq_ne
  have hf : conj (z*(2*(1 : ℂ)-4)) * (z*(2*((1/2 : ℝ) : ℂ)-((4/5 : ℝ) : ℂ))) =
      (-2/5 : ℂ)*(Complex.normSq z : ℂ) := by
    rw [← Complex.mul_conj]
    push_cast; simp only [map_mul,map_sub,map_ofNat,map_one]; ring
  change 0 ≤ (conj (z*(2*((1 : ℝ) : ℂ)-((4 : ℝ) : ℂ))) *
    (z*(2*((1/2 : ℝ) : ℂ)-((4/5 : ℝ) : ℂ)))).re at h
  have hneg : (conj (z*(2*(1 : ℂ)-4)) * (z*(2*((1/2 : ℝ) : ℂ)-((4/5 : ℝ) : ℂ)))).re < 0 := by
    rw [hf]; norm_num [Complex.mul_re]; exact hz
  exact (not_lt_of_ge (by simpa only [Complex.ofReal_ofNat,Complex.ofReal_one] using h)) hneg
