import OMAStatements.S_mo_361852
/- Christian Remling discussed a special power-law setting in comments on June 1, 2020. The general result and proof here are this submission’s own. Credit: @Aryan-Poonacha -/
namespace L2S361852
open MeasureTheory UnitAddTorus AddCircle Set Filter
open scoped ENNReal Topology ComplexConjugate
abbrev T (d : ℕ) := Fin d → UnitAddCircle
noncomputable abbrev mu (d : ℕ) : Measure (T d) := Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)
theorem vol_eq (d : ℕ) : (volume : Measure (T d)) = mu d := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
  simp_rw [h]
noncomputable def poly {d : ℕ} (c : (Fin d → ℤ) → ℝ) (F : Finset (Fin d → ℤ)) : C(T d,ℂ) :=
  ∑ n ∈ F, (c n : ℂ) • mFourier n
theorem poly_apply {d} (c) (F) (x : T d) :
    poly c F x = ∑ n ∈ F, (c n : ℂ) * mFourier n x := by simp [poly,ContinuousMap.sum_apply,smul_eq_mul]
theorem char_sub {d} (n : Fin d → ℤ) (x y : T d) :
    mFourier n (x-y) = mFourier n x * conj (mFourier n y) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, zsmul_add, smul_neg, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj, Finset.prod_mul_distrib, map_prod]
end L2S361852

namespace L2S361852
open MeasureTheory UnitAddTorus AddCircle Set Filter
open scoped ENNReal Topology
theorem approx {d : ℕ} (g : T d → ℂ) (hg : MemLp g 2 (mu d)) (c : (Fin d → ℤ) → ℝ)
    (hc : ∀ n, (∫ x, g x * mFourier (-n) x ∂mu d) = (c n : ℂ))
    (S : Finset (Fin d → ℤ)) (a : ℝ) (ha : 0 < a) :
    ∃ F : Finset (Fin d → ℤ), S ⊆ F ∧ ∫ x, ‖poly c F x - g x‖ ∂mu d ≤ a := by
  classical
  let G := hg.toLp g
  have hcoeff (n : Fin d → ℤ) : mFourierCoeff G n = (c n : ℂ) := by
    rw [← hc n]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change mFourier (-n) x * G x = _
    rw [show G x=g x from hx,mul_comm]
  have H := hasSum_mFourier_series_L2 G
  simp_rw [hcoeff] at H
  obtain ⟨F,hSF,hF⟩ := ((eventually_ge_atTop S).and (Metric.tendsto_nhds.mp H a ha)).exists
  refine ⟨F,hSF,?_⟩
  let P := ContinuousMap.toLp 2 (mu d) ℂ (poly c F)
  have hPn : ‖P-G‖ < a := by
    rw [dist_eq_norm] at hF
    change ‖(ContinuousMap.toLp 2 (mu d) ℂ) (∑ n ∈ F, (c n:ℂ) • mFourier n) - G‖ < a
    rw [map_sum]
    simp only [map_smul]
    exact hF
  have hae : (fun x => poly c F x - g x) =ᵐ[mu d] (P-G : Lp ℂ 2 (mu d)) := by
    filter_upwards [Lp.coeFn_sub P G,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (mu d) (poly c F),hg.coeFn_toLp] with x h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (·-·) h₂ h₃) |>.symm
  rw [integral_congr_ae (hae.mono fun x hx => congrArg norm hx),
    integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
    ← eLpNorm_one_eq_lintegral_enorm]
  apply le_trans _ hPn.le
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _))
end L2S361852

namespace L2S361852
open MeasureTheory Set Filter
open scoped ENNReal Topology
theorem avg_upper {d : ℕ} (P : C(T d,ℂ)) (g : T d → ℂ) (hg : Integrable g (mu d))
    (U : Set (T d)) (hU : IsOpen U) (B : ℝ)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ‖g (x-y)‖ ≤ B)
    (herr : (∫ x, ‖P x-g x‖ ∂mu d) ≤ (mu d).real U) :
    ‖∫ x in U, ∫ y in U, P (x-y) ∂mu d ∂mu d‖ ≤ (B+1)*((mu d).real U)^2 := by
  letI : (mu d).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (mu d)
  have he : Integrable (fun z => ‖P z - g z‖) (mu d) :=
    (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.sub hg).norm
  have hpt (x : T d) (hx : x ∈ U) :
      ‖∫ y in U, P (x-y) ∂mu d‖ ≤ (B+1)*(mu d).real U := by
    have hxE := he.comp_sub_left x
    have hxP : Integrable (fun y => P (x-y)) (mu d) :=
      (P.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ y in U, ‖P (x-y)‖ ∂mu d := norm_integral_le_integral_norm _
      _ ≤ ∫ y in U, ‖P (x-y) - g (x-y)‖ + B ∂mu d := by
        apply integral_mono_ae hxP.norm.integrableOn (hxE.integrableOn.add (integrable_const _))
        filter_upwards [ae_restrict_mem (μ := mu d) hU.measurableSet] with y hy
        exact (norm_le_norm_sub_add (P (x-y)) (g (x-y))).trans (add_le_add_right (hb x hx y hy) _)
      _ = (∫ y in U, ‖P (x-y) - g (x-y)‖ ∂mu d) + (mu d).real U * B := by
        rw [integral_add hxE.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
      _ ≤ (B+1)*(mu d).real U := by
        have hle := setIntegral_le_integral (s := U) hxE (Eventually.of_forall (fun y => norm_nonneg (P (x-y)-g (x-y))))
        change (∫ y in U, ‖P (x-y)-g (x-y)‖ ∂mu d) ≤ (∫ y, (fun z => ‖P z-g z‖) (x-y) ∂mu d) at hle
        rw [integral_sub_left_eq_self (fun z => ‖P z-g z‖) (mu d) x] at hle
        linarith
  have h := norm_integral_le_of_norm_le_const (μ := (mu d).restrict U)
    ((ae_restrict_mem hU.measurableSet).mono hpt)
  simpa [Measure.real,Measure.restrict_apply_univ, pow_two,mul_assoc] using h
end L2S361852

namespace L2S361852
open MeasureTheory UnitAddTorus Set Filter
open scoped ENNReal Topology ComplexConjugate
noncomputable def moment {d} (U : Set (T d)) (n : Fin d → ℤ) : ℂ := ∫ x in U, mFourier n x ∂mu d

theorem avg_identity {d} (U : Set (T d)) (c : (Fin d → ℤ) → ℝ) (F : Finset (Fin d → ℤ)) :
    (∫ x in U, ∫ y in U, poly c F (x-y) ∂mu d ∂mu d) =
      ((∑ n ∈ F, c n * ‖moment U n‖^2 : ℝ) : ℂ) := by
  classical
  have int (n : Fin d → ℤ) : Integrable (mFourier n) (mu d) :=
    (mFourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inner (x : T d) : (∫ y in U, poly c F (x-y) ∂mu d) =
      ∑ n ∈ F, (c n : ℂ) * mFourier n x * conj (moment U n) := by
    simp_rw [poly_apply,char_sub,← mul_assoc]
    rw [integral_finsetSum F]
    · simp only [integral_const_mul, integral_conj, moment]
    · intro i _
      apply Integrable.integrableOn
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
  simp_rw [inner]
  rw [integral_finsetSum F]
  · push_cast
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_mul_const, integral_const_mul]
    change (c n : ℂ)*moment U n * conj (moment U n) = _
    rw [mul_assoc,Complex.mul_conj']
  · intro i _
    exact (((int i).const_mul _).mul_const _).integrableOn

theorem moment_lower {d} (U : Set (T d)) (hU : IsOpen U) (n : Fin d → ℤ)
    (h : ∀ x ∈ U, (1/2:ℝ) ≤ (mFourier n x).re) :
    (mu d).real U/2 ≤ ‖moment U n‖ := by
  have hi := (mFourier n).continuous.integrable_of_hasCompactSupport (μ := mu d) (HasCompactSupport.of_compactSpace _)
  have hh := setIntegral_mono_on (μ := mu d) (integrable_const (1/2:ℝ)).integrableOn hi.re.integrableOn hU.measurableSet h
  rw [setIntegral_const,smul_eq_mul,integral_re hi.integrableOn] at hh
  exact (by simpa [moment,div_eq_mul_inv] using hh : (mu d).real U/2 ≤ (moment U n).re) |>.trans (Complex.re_le_norm _)
end L2S361852

namespace L2S361852
open MeasureTheory UnitAddTorus AddCircle Set Filter
open scoped Topology
theorem small_open {d : ℕ} {V : Set (T d)} (hV : V ∈ 𝓝 0) (S : Finset (Fin d → ℤ)) :
    ∃ U : Set (T d), IsOpen U ∧ (0:T d) ∈ U ∧
      (∀ x ∈ U, ∀ y ∈ U, x-y ∈ V) ∧ (∀ n ∈ S, ∀ x ∈ U, (1/2:ℝ) ≤ (mFourier n x).re) := by
  have hprod : (fun z : T d × T d => z.1-z.2) ⁻¹' V ∈ 𝓝 (0,0) :=
    continuous_sub.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hprod
  have hS : ∀ᶠ x : T d in 𝓝 0, ∀ n ∈ S, (1/2:ℝ) ≤ (mFourier n x).re := by
    apply S.eventually_all.mpr
    intro n _
    have he : (mFourier n (0 : T d)).re = 1 := by simp [mFourier,fourier_eval_zero]
    exact ((Complex.continuous_re.comp (mFourier n).continuous).continuousAt.eventually
      (lt_mem_nhds (by rw [he]; norm_num : (1/2:ℝ) < (mFourier n (0:T d)).re))).mono (fun _ h => h.le)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hA hB) hS)
  exact ⟨U,ho,h0,fun x hx y hy => hAB (a := (x,y)) ⟨(hU hx).1.1,(hU hy).1.2⟩,
    fun n hn x hx => (hU hx).2 n hn⟩
end L2S361852

open MeasureTheory UnitAddTorus L2S361852 Set Filter
open scoped Topology ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_361852.main := by
  classical
  intro d _ f hf c hc _ hpos _ hdiv _
  rw [vol_eq] at hf
  let g := fun x : T d => (f x : ℂ)
  have hg : MemLp g 2 (mu d) := hf.ofReal
  have hco (n : Fin d → ℤ) : (∫ x, g x * mFourier (-n) x ∂mu d) = (c n : ℂ) := by
    simpa only [vol_eq, g, mFourier, ContinuousMap.coe_mk,Pi.neg_apply] using hc n
  have hun : ∀ V ∈ 𝓝 (0:T d), ∀ B : ℝ, ∃ x ∈ V, B < |f x| := by
    intro V hV B
    by_contra! hbound
    apply hdiv
    apply summable_of_sum_le (c := 4*(B+1)) (fun n => (hpos n).le)
    intro S
    obtain ⟨U,hU,h0,hsub,hsmall⟩ := small_open hV S
    let a := (mu d).real U
    have ha : 0 < a := ENNReal.toReal_pos (hU.measure_pos (mu d) ⟨0,h0⟩).ne' (measure_ne_top _ _)
    obtain ⟨F,hSF,hF⟩ := approx g hg c hco S a ha
    have hib : Integrable g (mu d) := (memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num)))
    have hb (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ‖g (x-y)‖ ≤ B := by
      simpa [g,Real.norm_eq_abs] using hbound _ (hsub x hx y hy)
    have H := avg_upper (poly c F) g hib U hU B hb hF
    rw [avg_identity, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg
      (fun n _ => mul_nonneg (hpos n).le (sq_nonneg _)))] at H
    have hle : (∑ n ∈ S, c n)*(a/2)^2 ≤ (B+1)*a^2 := calc
      _ = ∑ n ∈ S, c n*(a/2)^2 := Finset.sum_mul ..
      _ ≤ ∑ n ∈ S, c n*‖moment U n‖^2 := Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (moment_lower U hU n (hsmall n hn)) 2) (hpos n).le
      _ ≤ ∑ n ∈ F, c n*‖moment U n‖^2 := Finset.sum_le_sum_of_subset_of_nonneg hSF
        (fun n _ _ => mul_nonneg (hpos n).le (sq_nonneg _))
      _ ≤ _ := H
    have hscale : 0 < (a/2)^2 := by positivity
    apply (mul_le_mul_iff_left₀ hscale).mp
    calc
      _ ≤ (B+1)*a^2 := hle
      _ = _ := by ring
  refine ⟨?_,hun⟩
  intro hcont
  have he : ∀ᶠ x in 𝓝 (0:T d), |f x| < |f 0|+1 :=
    hcont.abs.eventually (gt_mem_nhds (by linarith))
  obtain ⟨x,hx,hbig⟩ := hun {x | |f x| < |f 0|+1} he (|f 0|+1)
  exact (not_lt.mpr (le_of_lt hx)) hbig
