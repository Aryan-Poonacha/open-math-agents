import OMAStatements.S_mo_243820

open Real MeasureTheory Filter Set
open scoped FourierTransform Topology Interval ComplexConjugate
namespace OMA.S_mo_243820
noncomputable section

private def lap (s : ℝ) : ℂ := (Real.exp (-|s|) : ℝ)
private def density (t : ℝ) := (1+t^2)⁻¹

private theorem lap_integrable : Integrable lap := by
  have hp : IntegrableOn lap (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).ofReal.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    simp [lap,abs_of_pos hx]
  have hn : IntegrableOn lap (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0).ofReal.congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    change x ≤ 0 at hx
    simp [lap,abs_of_nonpos hx]
  simpa using hn.union hp

private theorem lap_fourier (v : ℝ) : 𝓕 lap v = (2*density (2*π*v) : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let w : ℝ := 2*π*v
  let h := fun s : ℝ => Complex.exp (((-2*π*s*v : ℝ) : ℂ)*Complex.I) * lap s
  change (∫ s : ℝ, h s) = _
  have hh : Integrable h := by
    apply lap_integrable.bdd_mul (c := 1) (by fun_prop)
    exact ae_of_all _ fun s => by rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
  have step (s : ℝ) : h s = Complex.exp (-(w:ℂ)*Complex.I*s - (|s| : ℝ)) := by
    simp only [h,lap,Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_add]
    congr 1
    dsimp [w]; push_cast; ring
  have hplus : (∫ s in Ioi (0:ℝ), h s) = -1/(-(w:ℂ)*Complex.I-1) := by
    trans ∫ s in Ioi (0:ℝ), Complex.exp ((-(w:ℂ)*Complex.I-1)*s)
    · apply setIntegral_congr_fun measurableSet_Ioi; intro s hs
      rw [step,abs_of_pos hs]; congr 1; ring
    · rw [integral_exp_mul_complex_Ioi (by simp [Complex.mul_re,Complex.sub_re])]; simp
  have hminus : (∫ s in Iic (0:ℝ), h s) = 1/(-(w:ℂ)*Complex.I+1) := by
    trans ∫ s in Iic (0:ℝ), Complex.exp ((-(w:ℂ)*Complex.I+1)*s)
    · apply setIntegral_congr_fun measurableSet_Iic; intro s hs
      rw [step,abs_of_nonpos hs,Complex.ofReal_neg]; congr 1; ring
    · rw [integral_exp_mul_complex_Iic (by simp [Complex.mul_re,Complex.add_re])]; simp
  rw [← integral_add_compl measurableSet_Iic hh,compl_Iic,hminus,hplus]
  change _ = ((2*density w : ℝ) : ℂ)
  simp only [density,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  have hp : -(w:ℂ)*Complex.I+1 ≠ 0 := fun he => by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re he
  have hn : -(w:ℂ)*Complex.I-1 ≠ 0 := fun he => by simpa [Complex.sub_re,Complex.mul_re] using congrArg Complex.re he
  have hw : 1+(w:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+w^2 ≠ 0 by positivity)
  rw [neg_div,← sub_eq_add_neg,div_sub_div _ _ hp hn]
  have hden : (-(w:ℂ)*Complex.I+1)*(-(w:ℂ)*Complex.I-1) = -(1+(w:ℂ)^2) := by
    linear_combination (w:ℂ)^2*Complex.I_sq
  rw [hden,div_neg]
  ring

private theorem cos_density (s : ℝ) : (∫ t : ℝ, cos (t*s)*density t) = π*Real.exp (-|s|) := by
  have hπ : (2:ℝ)*π ≠ 0 := by positivity
  have hi : Integrable (fun v : ℝ => density (2*π*v)) := by
    exact (integrable_comp_mul_left_iff density hπ).mpr integrable_inv_one_add_sq
  have hfo : Integrable (𝓕 lap) := by
    simp_rw [show 𝓕 lap = (fun v : ℝ => ((2*density (2*π*v) : ℝ) : ℂ)) from funext lap_fourier]
    exact (hi.const_mul 2).ofReal
  have h := lap_integrable.fourierInv_fourier_eq hfo (v := s) (show ContinuousAt lap s by unfold lap; fun_prop)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  simp_rw [lap_fourier,smul_eq_mul] at h
  let g := fun v : ℝ => Complex.exp (↑(-2*π*v*(-s))*Complex.I) * ((2*density (2*π*v) : ℝ) : ℂ)
  have hg : Integrable g := by
    refine (hi.const_mul 2).ofReal.bdd_mul (c := 1) (by fun_prop) ?_
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have hh := congrArg Complex.re h
  change (∫ v, g v).re = Real.exp (-|s|) at hh
  rw [← show (∫ v, (g v).re) = (∫ v, g v).re from integral_re hg] at hh
  have he (v : ℝ) : (g v).re = 2*(cos ((2*π*v)*s)*density (2*π*v)) := by
    simp only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
    rw [show -2*π*v*(-s) = 2*π*v*s by ring]; ring
  simp_rw [he] at hh
  rw [integral_const_mul] at hh
  have hs := Measure.integral_comp_mul_left (fun t : ℝ => cos (t*s)*density t) (2*π)
  change (∫ v : ℝ, cos ((2*π*v)*s)*density (2*π*v)) = _ at hs
  rw [hs,smul_eq_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)*π)⁻¹)] at hh
  field_simp at hh
  linarith


private theorem sinc_base (y : ℝ) (hy : 0 < y) :
    (2/π)*(∫ t in Ioi (0:ℝ), sinc t * density (y*t)) = 1-exp (-1/y) := by
  let a := 1/y
  have ha : 0 < a := by dsimp [a]; positivity
  have inner_cos (t : ℝ) : (∫ s in (0:ℝ)..a, cos (t*s)) = a*sinc (a*t) := by
    by_cases ht : t = 0
    · simp [ht]
    rw [intervalIntegral.integral_comp_mul_left _ ht,integral_cos,
      sinc_of_ne_zero (mul_ne_zero ha.ne' ht)]
    simp [mul_comm t a]; field_simp
  let : IsFiniteMeasure (volume.restrict (uIoc 0 a)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_uIoc])
  have hd : Integrable density := integrable_inv_one_add_sq
  have hprod : Integrable (Function.uncurry fun s t : ℝ => density t * cos (t*s))
      ((volume.restrict (uIoc 0 a)).prod volume) := by
    apply (hd.comp_snd (volume.restrict (uIoc 0 a))).mul_bdd (c := 1)
    · fun_prop
    · exact ae_of_all _ fun _ => abs_cos_le_one _
  have hf : π*(1-exp (-a)) = a*∫ t : ℝ, sinc (a*t)*density t := calc
    _ = ∫ s in (0:ℝ)..a, π*exp (-s) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,integral_exp]
      simp
    _ = ∫ s in (0:ℝ)..a, ∫ t : ℝ, density t*cos (t*s) := by
      apply intervalIntegral.integral_congr; intro s hs
      rw [uIcc_of_le ha.le] at hs
      simp only
      simpa [mul_comm (density _),abs_of_nonneg hs.1] using (cos_density s).symm
    _ = _ := by
      rw [intervalIntegral_integral_swap hprod]
      simp_rw [intervalIntegral.integral_const_mul,inner_cos]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
  let J := fun t => sinc t*density (y*t)
  have sub (t : ℝ) : J (a*t) = sinc (a*t)*density t := by
    dsimp [J,a]; congr 2; field_simp
  have hsub := Measure.integral_comp_mul_left J a
  simp_rw [sub] at hsub
  rw [abs_of_pos (inv_pos.mpr ha),smul_eq_mul] at hsub
  have he := @integral_comp_abs J
  have hsym (t : ℝ) : J |t| = J t := by
    rcases abs_choice t with h | h <;> simp [h,J,density,Real.sinc_neg]
  simp_rw [hsym] at he
  change (2/π)*(∫ t in Ioi (0:ℝ), J t) = _
  rw [hsub,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,he] at hf
  dsimp [a] at hf
  rw [show -(1/y) = -1/y by ring] at hf
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff Real.pi_ne_zero).mpr
  linarith only [hf]


private def ang (n : ℕ) (v : ℝ) :=
  cos (arctan v) * cos ((1+2*(n:ℝ))*arctan v)

private theorem ang_sum {r : ℝ} (hr : |r| < 1) (v : ℝ) :
    HasSum (fun n : ℕ => r^n*ang n v)
      ((1-r) / ((1-r)^2+((1+r)*v)^2)) := by
  let θ := arctan v
  let u := Complex.exp (θ*Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hq : ‖(r:ℂ)*u^2‖ < 1 := by simpa [norm_mul,norm_pow,hu,Complex.norm_real,Real.norm_eq_abs] using hr
  have h := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hq).mul_left ((cos θ : ℂ)*u))
  have term (n : ℕ) : (((cos θ : ℂ)*u)*((r:ℂ)*u^2)^n).re = r^n * ang n v := by
    have he : u*(u^2)^n = Complex.exp ((((1+2*(n:ℝ))*θ : ℝ) : ℂ)*Complex.I) := by
      dsimp [u]; rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_pow,show ((cos θ : ℂ)*u)*((r:ℂ)^n*(u^2)^n) = ((r^n*cos θ : ℝ) : ℂ)*(u*(u^2)^n) by push_cast; ring,he]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
    dsimp [ang,θ]; ring
  simp_rw [term] at h
  convert! h using 1
  let w : ℂ := (1-r : ℝ) - (((1+r)*v : ℝ) : ℂ)*Complex.I
  have hc : cos θ ≠ 0 := (Real.cos_arctan_pos v).ne'
  have hsin : sin θ = v*cos θ := by simp [θ,Real.sin_arctan,Real.cos_arctan,div_eq_mul_inv]
  have hcj : (starRingEnd ℂ) u - (r:ℂ)*u = (cos θ : ℂ)*w := by
    dsimp [u,w]
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,hsin]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]; ring
  have hunit : u*(starRingEnd ℂ) u = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  have hrel : 1-(r:ℂ)*u^2 = ((cos θ : ℂ)*u)*w := by
    calc _ = u*((starRingEnd ℂ) u-(r:ℂ)*u) := by rw [mul_sub,hunit]; ring
         _ = _ := by rw [hcj]; ring
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp [w,Complex.sub_re,Complex.mul_re] at this
    linarith [le_abs_self r]
  rw [hrel,mul_inv_rev]
  have hs : (cos θ : ℂ)*u*(w⁻¹*((cos θ : ℂ)*u)⁻¹) = w⁻¹ := by
    rw [mul_left_comm, mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hu0),mul_one]
  rw [hs,Complex.inv_re]
  simp [w,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,
    sq,div_eq_mul_inv] <;> ring

private def item (n : ℕ) (x : ℝ) : ℝ := (2/π)*(∫ t in Ioi (0:ℝ), sinc t * ang n (x*t))

private theorem angle_major {x : ℝ} (hx : 0 < x) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ ∀ n : ℕ, ∀ t ∈ Ioi (0:ℝ),
      |sinc t*ang n (x*t)| ≤ B t := by
  let B := fun t : ℝ => if t ≤ 1 then 1 else (1/x)*t^(-2:ℝ)
  refine ⟨B,?_,?_⟩
  · have hnear : IntegrableOn B (Ioc 0 1) := by
      apply (integrableOn_const (C := (1:ℝ)) (s := Ioc 0 1) (μ := volume) (by simp)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [B,ht.2]
    have hfar : IntegrableOn B (Ioi 1) := by
      apply ((integrableOn_Ioi_rpow_of_lt (c := 1) (by norm_num : (-2:ℝ) < -1) (by norm_num)).const_mul (1/x)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [B,not_le.mpr (show 1 < t from ht)]
    exact (hnear.union hfar).mono_set (by intro t ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht,h⟩; exact Or.inr (lt_of_not_ge h))
  · intro n t ht
    change 0 < t at ht
    have hcos := abs_cos_le_one ((1+2*(n:ℝ))*arctan (x*t))
    rw [ang,abs_mul,abs_mul]
    calc
      _ ≤ |sinc t| * |cos (arctan (x*t))| := by nlinarith [mul_nonneg (abs_nonneg (sinc t)) (mul_nonneg (abs_nonneg (cos (arctan (x*t)))) (sub_nonneg.mpr hcos))]
      _ ≤ _ := by
           by_cases h : t ≤ 1
           · simp only [B,if_pos h]; exact mul_le_one₀ (abs_sinc_le_one _) (abs_nonneg _) (abs_cos_le_one _)
           · simp only [B,if_neg h,sinc_of_ne_zero ht.ne',abs_div,abs_of_pos ht,cos_arctan,
               abs_of_pos (by positivity : 0 < 1/√(1+(x*t)^2))]
             have hs : x*t ≤ √(1+(x*t)^2) := by
               nlinarith [Real.sq_sqrt (show 0 ≤ 1+(x*t)^2 by positivity),Real.sqrt_nonneg (1+(x*t)^2)]
             rw [show (-2:ℝ) = -(2:ℕ) by norm_num,Real.rpow_neg ht.le,Real.rpow_natCast]
             calc _ ≤ (1/t)*(1/(x*t)) := by gcongr; exact abs_sin_le_one _
                  _ = _ := by field_simp


private theorem difference_series {x r : ℝ} (hx : 0 < x) (hr : |r| < 1) :
    HasSum (fun n : ℕ => (1-item n x)*r^n) (exp (-(1-r)/(x*(1+r)))/(1-r)) := by
  obtain ⟨B,hB,hBd⟩ := angle_major hx
  have hminus : 0 < 1-r := by linarith [(abs_lt.mp hr).2]
  have hplus : 0 < 1+r := by linarith [(abs_lt.mp hr).1]
  let y := x*(1+r)/(1-r)
  have hy : 0 < y := div_pos (mul_pos hx hplus) hminus
  have geom := hasSum_geometric_of_lt_one (abs_nonneg r) hr
  have hg : HasSum (fun n : ℕ => ∫ t in Ioi (0:ℝ), r^n*(sinc t*ang n (x*t)))
      (∫ t in Ioi (0:ℝ), (1-r)⁻¹*(sinc t*density (y*t))) := by
    apply hasSum_integral_of_dominated_convergence (fun n t => |r|^n*B t)
    · intro n; dsimp [ang]; fun_prop
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_mul,abs_pow]; gcongr; exact hBd n t ht
    · exact ae_of_all _ fun t => (geom.mul_right (B t)).summable
    · simp_rw [(geom.mul_right _).tsum_eq]; exact hB.const_mul _
    · apply ae_of_all; intro t
      convert! (ang_sum hr (x*t)).mul_left (sinc t) using 1
      · funext n; ring
      · dsimp [density,y]; field_simp
  simp_rw [integral_const_mul] at hg
  have hbase := sinc_base y hy
  have hh := (hasSum_geometric_of_norm_lt_one (show ‖r‖ < 1 from hr)).sub (hg.mul_left (2/π))
  convert! hh using 1
  · funext n; dsimp [item]; ring
  · have hhx : -1/y = -(1-r)/(x*(1+r)) := by dsimp [y]; field_simp
    rw [hhx] at hbase
    field_simp [hminus.ne',Real.pi_ne_zero] at hbase ⊢
    linarith only [hbase]


private def wave (b u : ℝ) : ℂ := Complex.exp (-(u^2/2 : ℝ) + (b*u : ℝ)*Complex.I)
private def moment (b : ℝ) (n : ℕ) := ∫ u : ℝ, (u:ℂ)^n*wave b u
private def coeffG (b : ℝ) (n : ℕ) : ℝ := Complex.normSq (moment b n)/n.factorial
private def wave2 (b r : ℝ) (z : ℝ × ℝ) : ℂ :=
  (wave b z.1 * (starRingEnd ℂ) (wave b z.2)) * Complex.exp ((r*z.1*z.2 : ℝ) : ℂ)

private theorem norm_wave (b u : ℝ) : ‖wave b u‖ = exp (-(u^2/2)) := by
  simp [wave,Complex.norm_exp,Complex.add_re,Complex.mul_re,← Complex.ofReal_pow]

private theorem major_gauss {r : ℝ} (hr : |r| < 1) :
    Integrable (fun z : ℝ × ℝ => exp (-(z.1^2/2))*exp (-(z.2^2/2))*exp |r*z.1*z.2|) := by
  let c := (1-|r|)/2
  have hc : 0 < c := by dsimp [c]; linarith
  apply ((integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)).mono' (by fun_prop)
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [abs_mul,abs_mul]
  dsimp [c]
  have hh : 2 * |z.1| * |z.2| ≤ z.1^2+z.2^2 := by nlinarith [sq_nonneg (|z.1|-|z.2|),sq_abs z.1,sq_abs z.2]
  nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg r)]

private theorem wave2_int (b : ℝ) {r : ℝ} (hr : |r| < 1) : Integrable (wave2 b r) := by
  apply (major_gauss hr).mono' (by unfold wave2 wave; fun_prop)
  refine ae_of_all _ fun z => ?_
  dsimp [wave2]
  simp only [norm_mul,norm_wave,Complex.norm_conj,Complex.norm_exp,Complex.ofReal_re]
  gcongr; exact le_abs_self _

private theorem gaussian_series (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => (coeffG b n*r^n : ℝ)) (∫ z : ℝ × ℝ, wave2 b r z).re := by
  let A := fun n (z : ℝ × ℝ) => (wave b z.1*(starRingEnd ℂ) (wave b z.2)) *
    (((r*z.1*z.2 : ℝ) : ℂ)^n/(n.factorial : ℂ))
  let B := fun n (z : ℝ × ℝ) => (exp (-(z.1^2/2))*exp (-(z.2^2/2))) *
    (|r*z.1*z.2|^n/(n.factorial : ℝ))
  have hb (z : ℝ × ℝ) : HasSum (fun n => B n z)
      (exp (-(z.1^2/2))*exp (-(z.2^2/2))*exp |r*z.1*z.2|) := by
    simpa only [B,Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp |r*z.1*z.2|).mul_left (exp (-(z.1^2/2))*exp (-(z.2^2/2)))
  have hs : HasSum (fun n => ∫ z : ℝ × ℝ, A n z) (∫ z : ℝ × ℝ, wave2 b r z) := by
    apply hasSum_integral_of_dominated_convergence B
    · intro n; dsimp [A,wave]; fun_prop
    · intro n; apply ae_of_all; intro z
      simp [A,B,norm_mul,norm_div,norm_pow,norm_wave,Complex.norm_real,Real.norm_eq_abs]
    · exact ae_of_all _ fun z => (hb z).summable
    · simp_rw [(hb _).tsum_eq]; exact major_gauss hr
    · apply ae_of_all; intro z
      simpa only [wave2,Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp ((r*z.1*z.2 : ℝ) : ℂ)).mul_left (wave b z.1*(starRingEnd ℂ) (wave b z.2))
  have hv (n : ℕ) : (∫ z : ℝ × ℝ, A n z) = ((coeffG b n*r^n : ℝ) : ℂ) := by
    let j := fun u : ℝ => (u:ℂ)^n*wave b u
    have he (z : ℝ × ℝ) : A n z = ((r:ℂ)^n/n.factorial)*(j z.1*(starRingEnd ℂ) (j z.2)) := by
      dsimp [A,j]; push_cast; simp only [mul_pow,map_mul,map_pow,Complex.conj_ofReal]; ring
    simp_rw [he]
    rw [integral_const_mul,show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_mul j (fun v => (starRingEnd ℂ) (j v)),integral_conj,Complex.mul_conj]
    dsimp [j,coeffG,moment]; push_cast; ring
  have hs' := Complex.hasSum_re hs
  simpa only [hv,Complex.ofReal_re] using hs'


private def gaussK (r : ℝ) := √(2*π)*√(2*π/(1-r^2))

private theorem csqrt {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ)^(1/2 : ℂ)) = ((√t : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ht]; norm_num

private theorem gaussian_value (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    (∫ z : ℝ × ℝ, wave2 b r z).re = gaussK r *exp (-b^2/(1+r)) := by
  have hm := (abs_lt.mp hr).2
  have hp := (abs_lt.mp hr).1
  have hsq : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < 1+r by linarith)]
  let d : ℂ := ((r^2-1 : ℝ) : ℂ)/2
  let c : ℂ := (b*(1-r) : ℝ)*Complex.I
  let k : ℂ := -(b:ℂ)^2/2
  have hd : d.re < 0 := by dsimp [d]; simp only [Complex.div_ofNat_re,Complex.ofReal_re]; linarith
  have outer (u : ℝ) :
      (∫ v : ℝ, wave2 b r (u,v)) = ((√(2*π) : ℝ) : ℂ)*Complex.exp (d*u^2+c*u+k) := by
    let v1 : ℂ := (r*u : ℝ) - (b:ℂ)*Complex.I
    let v0 : ℂ := -(u:ℂ)^2/2+(b*u : ℝ)*Complex.I
    have hem (v : ℝ) : wave2 b r (u,v) = Complex.exp ((-(1/2):ℂ)*v^2+v1*v+v0) := by
      simp only [wave2,wave,← Complex.exp_conj,← Complex.exp_add]
      congr 1
      dsimp [v1,v0]; push_cast
      simp only [map_add,map_mul,map_neg,map_div₀,map_pow,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
      ring
    simp_rw [hem]
    rw [integral_cexp_quadratic (by norm_num : (-(1/2):ℂ).re < 0)]
    have hscale : (π:ℂ)/ -(-(1/2):ℂ) = ((2*π : ℝ) : ℂ) := by push_cast; ring
    rw [hscale,csqrt (by positivity)]
    congr 2
    dsimp [v0,v1,d,c,k]; push_cast
    linear_combination (b:ℂ)^2/2*Complex.I_sq
  have hres : (∫ z : ℝ × ℝ, wave2 b r z) = ((gaussK r*exp (-b^2/(1+r)) : ℝ) : ℂ) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,integral_prod _ (wave2_int b hr)]
    simp_rw [outer]
    rw [integral_const_mul,integral_cexp_quadratic hd]
    have hrd : ((1-r^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
    have hs : (π:ℂ)/(-d) = ((2*π/(1-r^2) : ℝ) : ℂ) := by
      dsimp [d]; push_cast; rw [← neg_div,neg_sub,div_div_eq_mul_div]; ring
    rw [hs,csqrt (div_nonneg (by positivity) hsq.le)]
    have harg : k-c^2/(4*d) = ((-b^2/(1+r) : ℝ) : ℂ) := by
      have hrr : (r:ℂ)^2-1 ≠ 0 := by exact_mod_cast (show r^2-1 ≠ 0 by linarith)
      have hrr' : 1+(r:ℂ) ≠ 0 := by exact_mod_cast (show 1+r ≠ 0 by linarith)
      dsimp [k,c,d]; push_cast
      rw [mul_pow,Complex.I_sq]
      field_simp [hrr,hrr']; ring
    rw [harg,← Complex.ofReal_exp]
    dsimp [gaussK]; push_cast; ring
  exact congrArg Complex.re hres

private theorem coeffG_pos_zero (b : ℝ) : 0 < coeffG b 0 := by
  have hs : HasSum (fun n : ℕ => coeffG b n*(0:ℝ)^n) (coeffG b 0) := by
    simpa only [pow_zero,mul_one] using (hasSum_single (f := fun n : ℕ => coeffG b n*(0:ℝ)^n) 0 (by intro n hn; simp [hn]))
  have h := hs.unique (gaussian_series b (r := 0) (by norm_num))
  rw [h,gaussian_value b (by norm_num : |(0:ℝ)| < 1)]
  dsimp [gaussK]; positivity

private theorem coeffG_pos_even (j : ℕ) : 0 < coeffG 0 (2*j) := by
  let g := fun u : ℝ => u^(2*j)*exp (-(u^2/2))
  have hi : Integrable g := by
    have hh := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := ((2*j : ℕ) : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) (2*j); linarith)
    simp_rw [Real.rpow_natCast] at hh
    convert! hh using 1; funext u; dsimp [g]; congr 2 <;> ring
  have hh : 0 < ∫ u, g u := integral_pos_of_integrable_nonneg_nonzero (by dsimp [g]; fun_prop) hi
    (fun u => by dsimp [g]; rw [mul_comm 2 j,pow_mul]; positivity) (x := 1) (by simp [g])
  have he (u : ℝ) : (u:ℂ)^(2*j)*wave 0 u = ((g u : ℝ) : ℂ) := by simp [g,wave]
  have hne : moment 0 (2*j) ≠ 0 := by
    unfold moment; simp_rw [he]; rw [show (∫ u, (g u : ℂ)) = ((∫ u, g u : ℝ) : ℂ) from integral_ofReal]; exact Complex.ofReal_ne_zero.mpr hh.ne'
  exact div_pos (Complex.normSq_pos.mpr hne) (by positivity)


private def convolution (b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), coeffG b k * coeffG 0 (n-k)

private theorem conv_nonneg (b : ℝ) (n : ℕ) : 0 ≤ convolution b n := by
  unfold convolution
  exact Finset.sum_nonneg fun k _ => mul_nonneg
    (div_nonneg (Complex.normSq_nonneg _) (by positivity))
    (div_nonneg (Complex.normSq_nonneg _) (by positivity))

private theorem conv_even (b : ℝ) (j : ℕ) : 0 < convolution b (2*j) := by
  unfold convolution
  apply Finset.sum_pos'
  · intro i _; exact mul_nonneg (div_nonneg (Complex.normSq_nonneg _) (by positivity))
      (div_nonneg (Complex.normSq_nonneg _) (by positivity))
  · refine ⟨0,by simp,?_⟩
    simpa using mul_pos (coeffG_pos_zero b) (coeffG_pos_even j)

private def shifted (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => convolution b n

private theorem shifted_pos (b : ℝ) (n : ℕ) : 0 < convolution b n + shifted b n := by
  rcases Nat.even_or_odd n with ⟨j,h⟩ | ⟨j,h⟩
  · rw [show n = 2*j by omega]
    apply add_pos_of_pos_of_nonneg (conv_even b j)
    cases 2*j with
    | zero => exact le_rfl
    | succ i => exact conv_nonneg b i
  · rw [show n = 2*j+1 by omega]
    exact add_pos_of_nonneg_of_pos (conv_nonneg _ _) (conv_even b j)

private def scale (x : ℝ) := exp (1/x)/(4*π^2)

private theorem positive_series {x r : ℝ} (hx : 0 < x) (hr : |r| < 1) :
    HasSum (fun n : ℕ => scale x*(convolution (√(2/x)) n+shifted (√(2/x)) n)*r^n)
      (exp (-(1-r)/(x*(1+r)))/(1-r)) := by
  let b := √(2/x)
  have hb : b^2 = 2/x := Real.sq_sqrt (by positivity)
  let v := gaussK r * exp (-b^2/(1+r)) * (gaussK r * exp (-(0:ℝ)^2/(1+r)))
  have hG (B : ℝ) := gaussian_series B hr
  have hs := hasSum_sum_range_mul_of_summable_norm (hG b).summable.norm (hG 0).summable.norm
  rw [(hG b).tsum_eq,(hG 0).tsum_eq,gaussian_value b hr,gaussian_value 0 hr] at hs
  have h : HasSum (fun n : ℕ => convolution b n*r^n) v := by
    convert! hs using 1
    funext n
    rw [convolution,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have he : k+(n-k)=n := by have := Finset.mem_range.mp hk; omega
    rw [← he, pow_add r k (n-k)]
    rw [he]; ring
  have h' : HasSum (fun n : ℕ => shifted b n*r^n) (r*v) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [shifted,pow_succ,mul_comm,mul_assoc,mul_left_comm] using h.mul_left r
  convert! (h.add h').mul_left (scale x) using 1
  · funext n; ring
  · have hm : 0 < 1-r := by linarith [(abs_lt.mp hr).2]
    have hp : 0 < 1+r := by linarith [(abs_lt.mp hr).1]
    have hsq : 0 < 1-r^2 := by nlinarith [mul_pos hm hp]
    have hK : gaussK r ^ 2 = 4*π^2/(1-r^2) := by
      rw [gaussK,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    have harg : -(1-r)/(x*(1+r)) = 1/x+ -b^2/(1+r) := by rw [hb]; field_simp; ring
    rw [harg,Real.exp_add]
    dsimp [v,scale]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,Real.exp_zero,mul_one]
    calc
      _ = exp (1/x)*exp (-b^2/(1+r))/(4*π^2)*((4*π^2/(1-r^2))*(1+r)) := by
        generalize exp (1/x) = u
        generalize exp (-b^2/(1+r)) = w
        field_simp [hm.ne',hsq.ne',Real.pi_ne_zero]; ring
      _ = _ := by rw [← hK]; ring

open scoped NNReal ENNReal

private theorem at_zero_series {a : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ r : ℝ, |r| < 1 → HasSum (fun n : ℕ => a n*r^n) (f r)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  let s : ℝ≥0 := 1/2
  have hs : (s:ℝ) = 1/2 := by norm_num [s]
  refine ⟨(s : ℝ≥0∞),?_,by norm_num [s],?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    have hh := (h s (by rw [hs]; norm_num)).summable.norm
    rw [hs] at hh ⊢
    simpa only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] using hh
  · intro y hy
    rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_coe_iff (abs_nonneg _)] at hy
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add]
    simpa only [mul_comm] using h y (by rw [hs] at hy; linarith)

end
end OMA.S_mo_243820

open OMA.S_mo_243820 in
theorem OMA.solution : type_of% @OMA.S_mo_243820.main := by
  intro n x hx
  have h₁ := at_zero_series (a := fun k => 1-item k x) (f := fun r => Real.exp (-(1-r)/(x*(1+r)))/(1-r)) (fun _ => difference_series hx)
  have h₂ := at_zero_series (a := fun k => scale x*(convolution (√(2/x)) k+shifted (√(2/x)) k))
    (f := fun r => Real.exp (-(1-r)/(x*(1+r)))/(1-r)) (fun _ => positive_series hx)
  have hc := congrFun (FormalMultilinearSeries.ofScalars_series_eq_iff _ _ _ |>.mp
    (h₁.eq_formalMultilinearSeries h₂)) n
  have hpos : 0 < scale x*(convolution (√(2/x)) n+shifted (√(2/x)) n) :=
    mul_pos (by dsimp [scale]; positivity) (shifted_pos _ _)
  have hlt : item n x < 1 := by linarith only [hc,hpos]
  convert! hlt using 1
  unfold item
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [sinc_of_ne_zero ht.ne',ang,Real.cos_arctan,show (x*t)^2 = t^2*x^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

