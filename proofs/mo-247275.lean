import OMAStatements.S_mo_247275

open Filter Set MeasureTheory AddCircle OMA.S_mo_247275
open scoped Topology

namespace OMA.S_mo_247275.Proof

noncomputable section

def cut (t : ℕ → ℝ) (a : ℕ → ℝ) (k : ℕ) (b : ℝ) : ℝ := if t k ≤ b then a k else 0
def mass (t : ℕ → ℝ) (a : ℕ → ℝ) (b : ℝ) : ℝ := ∑' k, cut t a k b

theorem cut_sum {t a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (b : ℝ) :
    HasSum (fun k ↦ cut t a k b) (mass t a b) := by
  apply Summable.hasSum
  apply hs.summable.of_nonneg_of_le
  · intro k; unfold cut; split <;> simp [ha]
  · intro k; unfold cut; split <;> simp [ha]

theorem mass_bounds {t a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (b : ℝ) :
    0 ≤ mass t a b ∧ mass t a b ≤ 1 := by
  refine ⟨tsum_nonneg (fun k ↦ by dsimp [cut]; split <;> simp [ha]),?_⟩
  exact hasSum_le (fun k ↦ by dsimp [cut]; split <;> simp [ha]) (cut_sum ha hs b) hs

theorem cut_meas (t a : ℕ → ℝ) (k : ℕ) : Measurable (cut t a k) :=
  measurable_const.ite measurableSet_Ici measurable_const

abbrev unitInterval := Ioc (0 : ℝ) 1

theorem cut_integral {t a : ℕ → ℝ} (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    {g g' : ℝ → ℂ} (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') (k : ℕ) :
    (∫ x in unitInterval, cut t a k x • g' x) = a k • (g 1 - g (t k)) := by
  have he (x : ℝ) : cut t a k x • g' x = a k • ((Ici (t k)).indicator g' x) := by
    simp only [cut,indicator_apply,mem_Ici]
    split <;> simp
  simp_rw [he]
  rw [integral_smul, setIntegral_indicator measurableSet_Ici]
  have hset : (unitInterval ∩ Ici (t k) : Set ℝ) =ᵐ[volume] Ioc (t k) 1 := by
    have h := (ae_eq_refl (μ := volume) unitInterval).inter (Ioi_ae_eq_Ici (a := t k) (μ := volume)).symm
    simpa [unitInterval,Ioc_inter_Ioi,max_eq_right (ht k).1] using h
  rw [setIntegral_congr_set hset, ← intervalIntegral.integral_of_le (ht k).2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable ..)]

-- Integrating the cumulative mass against a derivative recovers the weighted test.
theorem weighted_parts {t a : ℕ → ℝ} (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1)
    {g g' : ℝ → ℂ} (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') :
    HasSum (fun k ↦ a k • g (t k)) (g 1 - ∫ x in unitInterval, mass t a x • g' x) := by
  have hi : IntegrableOn (fun x ↦ ‖g' x‖) unitInterval := hc.norm.continuousOn.integrableOn_compact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.mono_set Ioc_subset_Icc_self
  have hx := hasSum_integral_of_dominated_convergence (μ := volume.restrict unitInterval)
    (F := fun k x ↦ cut t a k x • g' x) (f := fun x ↦ mass t a x • g' x)
    (fun k x ↦ a k * ‖g' x‖)
    (fun k ↦ (cut_meas t a k).aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun x ↦ by
      rw [norm_smul]; unfold cut; split <;> simp [Real.norm_eq_abs, abs_of_nonneg (ha k),
        mul_nonneg (ha k) (norm_nonneg _)])
    (Eventually.of_forall fun x ↦ (hs.mul_right (‖g' x‖)).summable)
    (by simp only [fun x ↦ (hs.mul_right ‖g' x‖).tsum_eq, one_mul]; exact hi)
    (Eventually.of_forall fun x ↦ (cut_sum ha hs x).smul_const (g' x))
  simp_rw [cut_integral ht hd hc] at hx
  have h := (hs.smul_const (g 1)).sub hx
  simpa only [smul_sub,sub_sub_cancel,one_smul] using h

-- Dominated convergence and integration by parts identify its limiting integral.
theorem smooth_test {a : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (ha : ∀ N k, 0 ≤ a N k) (hs : ∀ N, HasSum (a N) 1)
    (hm : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun N ↦ mass t (a N) x) atTop (𝓝 x))
    {g g' : ℝ → ℂ} (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') :
    Tendsto (fun N ↦ ∑' k, a N k • g (t k)) atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun x ↦ (hd x).continuousAt)
  have hi : IntegrableOn (fun x ↦ ‖g' x‖) unitInterval :=
    (hc.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict unitInterval)
    (F := fun N x ↦ mass t (a N) x • g' x) (f := fun x ↦ x • g' x) (fun x ↦ ‖g' x‖)
    (fun N ↦ (Measurable.tsum (fun k ↦ cut_meas t (a N) k)).aestronglyMeasurable.smul
      hc.aestronglyMeasurable) hi
    (fun N ↦ Eventually.of_forall fun x ↦ by
      obtain ⟨hn,h1⟩ := mass_bounds (t := t) (ha N) (hs N) x
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
      exact mul_le_of_le_one_left (norm_nonneg _) h1)
    (by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := 1)).symm]
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with x hx
      exact (hm x hx).smul tendsto_const_nhds)
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := g) (v' := g')
    continuous_id.continuousOn hgc.continuousOn (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hd x)
    (intervalIntegrable_const) (hc.intervalIntegrable ..)
  simp only [id_eq,one_smul,zero_smul,sub_zero] at hparts
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hparts
  simp_rw [fun N ↦ (weighted_parts ht (ha N) (hs N) hd hc).tsum_eq]
  convert tendsto_const_nhds.sub hlim using 2
  change (∫ x in (0:ℝ)..1, g x) = g 1 - ∫ x in unitInterval, x • g' x
  rw [hparts,sub_sub_cancel]

def shift (y : CircleSpace) : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ x + y) (measurePreserving_add_right haarAddCircle y)).toContinuousLinearMap

def S (a : ℕ → ℝ) (y : ℕ → CircleSpace) : H →L[ℂ] H := ∑' k, (a k : ℂ) • shift (y k)

theorem shift_weight_bound {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (y : ℕ → CircleSpace) (k : ℕ) :
    ‖(a k : ℂ) • shift (y k)‖ ≤ a k := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha k)]
  exact mul_le_of_le_one_right (ha k) (LinearIsometry.norm_toContinuousLinearMap_le _)

theorem S_lip {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (y : ℕ → CircleSpace) :
    LipschitzWith 1 (S a y) := by
  apply (S a y).lipschitz.weaken
  change ‖S a y‖ ≤ (1:ℝ)
  have hn := hs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (shift_weight_bound ha y)
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (shift_weight_bound ha y) hs.summable).trans_eq hs.tsum_eq)

theorem S_apply {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : HasSum a 1) (y : ℕ → CircleSpace) (f : H) :
    S a y f = ∑' k, (a k : ℂ) • translate (y k) f := by
  have h := hs.summable.of_norm_bounded (shift_weight_bound ha y)
  exact (ContinuousLinearMap.apply ℂ H f).map_tsum h

def P : H →L[ℂ] H := (innerSL ℂ (fourierLp 2 0 : H)).smulRight (fourierLp 2 0)

theorem P_apply (f : H) : P f = (∫ x, f x ∂haarAddCircle) • fourierLp 2 0 := by
  change (inner ℂ (fourierLp 2 0 : H) f) • (fourierLp 2 0 : H) = _
  have h := (HilbertBasis.repr_apply_apply (fourierBasis (T := (1 : ℝ))) f 0).symm.trans (fourierBasis_repr f 0)
  simpa [coe_fourierBasis,fourierCoeff,fourier_zero,-fourier_apply] using congrArg (fun z : ℂ ↦ z • (fourierLp 2 0 : H)) h

theorem eigen (n : ℤ) (y : CircleSpace) :
    translate y (fourierLp 2 n) = fourier n y • fourierLp 2 n := by
  let e : H := fourierLp 2 n
  have hm := measurePreserving_add_right (haarAddCircle : Measure CircleSpace) y
  have he : (e : CircleSpace → ℂ) =ᵐ[haarAddCircle] fourier n := coeFn_fourierLp .. 
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving e hm,Lp.coeFn_smul (fourier n y) e, he,
    hm.quasiMeasurePreserving.ae_eq_comp he] with x h1 h2 h3 h4
  change (Lp.compMeasurePreserving _ hm e) x = (fourier n y • e) x
  rw [h1,h2,Pi.smul_apply,h3,h4]
  simp [fourier_apply,toCircle_add,mul_comm]

theorem char_test {a : ℕ → ℕ → ℝ} (ha : ∀ N k, 0 ≤ a N k) (hs : ∀ N, HasSum (a N) 1)
    (γ : ℝ) (hm : ∀ b ∈ Ioo (0 : ℝ) 1, Tendsto
      (fun N ↦ ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0) atTop (𝓝 b))
    (n : ℤ) :
    Tendsto (fun N ↦ S (a N) (fun k ↦ (((k : ℝ)*γ : ℝ) : CircleSpace)) (fourierLp 2 n))
      atTop (𝓝 (P (fourierLp 2 n))) := by
  let t (k : ℕ) := Int.fract ((k:ℝ)*γ)
  let g (x : ℝ) := fourier n (x : CircleSpace)
  have hgc : Continuous g := (fourier n).continuous.comp (AddCircle.continuous_mk' 1)
  have hlim := smooth_test (t := t)
    (fun k ↦ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩) ha hs hm
    (g := g) (fun x ↦ hasDerivAt_fourier 1 n x) (continuous_const.mul hgc)
  let y (k : ℕ) := (((k : ℝ)*γ : ℝ) : CircleSpace)
  have haN (N) : S (a N) y (fourierLp 2 n) = (∑' k, a N k • g (t k)) • (fourierLp 2 n : H) := by
    rw [S_apply (ha N) (hs N)]
    have hnorm (k) : ‖a N k • g (t k)‖ ≤ a N k := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha N k),show ‖g (t k)‖ = 1 from Circle.norm_coe _,mul_one]
    rw [← ((hs N).summable.of_norm_bounded hnorm).tsum_smul_const]
    apply tsum_congr
    intro k
    simp only [eigen,smul_smul,Complex.real_smul, g,t,AddCircle.coe_fract,y]
  have hi := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (fourier n) 0 0
  have hvalue : (∫ x in (0 : ℝ)..1, g x) = (Pi.single (M := fun _ : ℤ ↦ ℂ) n 1) 0 := by
    simpa [fourierCoeff_fourier, -fourier_apply,fourier_zero,g] using hi.symm
  have hpval : (∫ x, (fourierLp 2 n : H) x ∂haarAddCircle) = (Pi.single (M := fun _ : ℤ ↦ ℂ) n 1) 0 := by
    rw [integral_congr_ae (coeFn_fourierLp 2 n)]
    have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
    simpa [fourierCoeff,-fourier_apply,fourier_zero] using h
  change Tendsto (fun N ↦ S (a N) y (fourierLp 2 n)) _ _
  simp_rw [haN]
  have h := hlim.smul (tendsto_const_nhds (x := (fourierLp 2 n : H)))
  rw [P_apply,hpval]
  rw [hvalue] at h
  by_cases hn : n = 0
  · subst n; exact h
  · simpa [Pi.single_apply,Ne.symm hn] using h

end

end OMA.S_mo_247275.Proof

open OMA.S_mo_247275.Proof

theorem OMA.solution : type_of% @OMA.S_mo_247275.main := by
  intro a ha hs γ _ hm f
  let y (k : ℕ) := (((k : ℝ)*γ : ℝ) : CircleSpace)
  -- The row operators are contractions. Convergence therefore holds on a closed
  -- subspace containing every Fourier character.
  let good : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun N ↦ S (a N) y z) atTop (𝓝 (P z))}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by simpa only [Set.mem_ofPred_eq,map_add] using hx.add hy
      smul_mem' := fun c z hz ↦ by simpa only [Set.mem_ofPred_eq,map_smul] using hz.const_smul c }
  have heq := LipschitzWith.uniformEquicontinuous (fun N ↦ ⇑(S (a N) y)) 1
    (fun N ↦ S_lip (ha N) (hs N) y)
  have hclosed : IsClosed (good : Set H) := heq.equicontinuous.isClosed_setOfPred_tendsto P.continuous
  have incl : Submodule.span ℂ (range (fun n : ℤ ↦ (fourierLp 2 n : H))) ≤ good :=
    Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact char_test ha hs γ hm n)
  have htop := Submodule.topologicalClosure_minimal _ incl hclosed
  rw [span_fourierLp_closure_eq_top (by norm_num)] at htop
  have hh : f ∈ good := htop Submodule.mem_top
  change Tendsto (fun N ↦ S (a N) y f) _ (𝓝 (P f)) at hh
  simpa only [fun N ↦ S_apply (ha N) (hs N) y f,P_apply] using hh
