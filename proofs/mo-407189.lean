import OMAStatements.S_mo_407189

open Filter MeasureTheory Metric Set OMA.S_mo_407189
open scoped Topology ENNReal NNReal

private theorem circle_cover : HasBesicovitchCovering Circle := by
  obtain ⟨N, t, ht, h⟩ := HasBesicovitchCovering.no_satelliteConfig (α := ℂ)
  refine ⟨N,t,ht,⟨fun s => h.false ?_⟩⟩
  exact ⟨fun i => (s.c i : ℂ), s.r, s.rpos, s.h, s.hlast, s.inter⟩

private theorem ball_domination {a b : Measure Circle} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hn : ¬ a ≤ b) : ∃ (w : Circle) (δ : ℝ), 0 < δ ∧
      ∀ s, 0 < s → s < δ → b (closedBall w s) ≤ a (closedBall w s) := by
  let _ := circle_cover
  let m := a+b
  have ha : a ≪ m := (Measure.AbsolutelyContinuous.rfl).add_right b
  have hb : b ≪ m := (Measure.AbsolutelyContinuous.rfl).add_right' a
  have hn' : ¬ a.rnDeriv m ≤ᵐ[m] b.rnDeriv m := by
    intro hh
    exact hn (by simpa only [Measure.withDensity_rnDeriv_eq a m ha,
      Measure.withDensity_rnDeriv_eq b m hb] using withDensity_mono hh)
  have hx : ∃ w, b.rnDeriv m w < a.rnDeriv m w ∧
      Tendsto (fun s => a (closedBall w s) / m (closedBall w s)) (𝓝[>] 0) (𝓝 (a.rnDeriv m w)) ∧
      Tendsto (fun s => b (closedBall w s) / m (closedBall w s)) (𝓝[>] 0) (𝓝 (b.rnDeriv m w)) := by
    by_contra! H
    apply hn'
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv a m, Besicovitch.ae_tendsto_rnDeriv b m] with w aw bw
    by_contra! hw
    exact H w hw aw bw
  obtain ⟨w,hw,atw,btw⟩ := hx
  have he := btw.eventually_lt atw hw
  obtain ⟨δ,hδ,h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  refine ⟨w,δ,hδ,fun s hs hsδ => ?_⟩
  have hh := h (show s ∈ Ioo 0 δ from ⟨hs,hsδ⟩)
  by_contra! hrev
  exact (not_le_of_gt hh) (ENNReal.div_le_div_right hrev.le _)

private theorem kden {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℝ) :
    0 < (1-r)^2 + r*s^2 := by positivity

private theorem knum {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < 1-r^2 := by
  nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]

private theorem kcont {r : ℝ} (hr : 0 < r) (hr' : r < 1) (w : Circle) :
    Continuous (fun z : Circle => kernel r (dist z w)) := by
  unfold kernel
  exact continuous_const.div (by fun_prop) (fun z => (kden hr hr' _).ne')

private theorem knonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℝ) : 0 ≤ kernel r s :=
  div_nonneg (knum hr hr').le (kden hr hr' s).le

private theorem kint {r : ℝ} (hr : 0 < r) (hr' : r < 1) (w : Circle)
    (m : Measure Circle) [IsFiniteMeasure m] : Integrable (fun z => kernel r (dist z w)) m :=
  (kcont hr hr' w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


private theorem local_kernel_bound {a b : Measure Circle} [IsFiniteMeasure a] [IsFiniteMeasure b]
    {w : Circle} {δ r : ℝ} (hδ : 0 < δ)
    (hball : ∀ s, 0 < s → s < δ → b (closedBall w s) ≤ a (closedBall w s))
    (hr : 0 < r) (hr' : r < 1) :
    part b w r ≤ part a w r + kernel r δ * b.real univ := by
  let T := kernel r δ
  let F := fun z : Circle => max (kernel r (dist z w) - T) 0
  have hF : Continuous F := ((kcont hr hr' w).sub continuous_const).max continuous_const
  have hFi (m : Measure Circle) [IsFiniteMeasure m] : Integrable F m :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos (z : Circle) : 0 ≤ F z := le_max_right _ _
  have ht0 : 0 ≤ T := knonneg hr hr' _
  have hcomp : ∫ z, F z ∂b ≤ ∫ z, F z ∂a := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hpos)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hFi b) (.of_forall hpos),
      ofReal_integral_eq_lintegral_ofReal (hFi a) (.of_forall hpos),
      lintegral_eq_lintegral_meas_le b (.of_forall hpos) hF.aemeasurable,
      lintegral_eq_lintegral_meas_le a (.of_forall hpos) hF.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))),
      ae_restrict_of_ae (volume.ae_ne (kernel r 0-T))] with t ht htne
    change 0 < t at ht
    let u := t+T
    have hu : 0 < u := by dsimp [u]; linarith
    let L := ((1-r^2)/u-(1-r)^2)/r
    have hL (s : ℝ) : u ≤ kernel r s ↔ s^2 ≤ L := by
      unfold kernel L
      simp only [le_div_iff₀ (kden hr hr' _), le_div_iff₀ hr, le_sub_iff_add_le, le_div_iff₀ hu]
      constructor <;> intro hh <;> nlinarith only [hh]
    have hL' (s : ℝ) : u < kernel r s ↔ s^2 < L := by
      unfold kernel L
      simp only [lt_div_iff₀ (kden hr hr' _), lt_div_iff₀ hr, lt_sub_iff_add_lt, lt_div_iff₀ hu]
      constructor <;> intro hh <;> nlinarith only [hh]
    have hlevel (z : Circle) : t ≤ F z ↔ (dist z w)^2 ≤ L := by
      rw [← hL]
      change t ≤ max _ 0 ↔ t+T ≤ _
      rw [le_max_iff, or_iff_left ht.not_ge, le_sub_iff_add_le]
    by_cases hneg : L < 0
    · have hh : {z : Circle | t ≤ F z} = ∅ := by
        ext z
        simp only [mem_ofPred_eq, notMem_empty, iff_false, hlevel]
        exact not_le.mpr (hneg.trans_le (sq_nonneg _))
      simp [hh]
    · have hLpos : 0 < L := by
        have hne : u ≠ kernel r 0 := by dsimp [u]; intro h; apply htne; linarith
        have hu0 : u ≤ kernel r 0 := (hL 0).mpr (by simpa using le_of_not_gt hneg)
        simpa using (hL' 0).mp (lt_of_le_of_ne hu0 hne)
      have hcut : L < δ^2 := by
        apply lt_of_not_ge
        intro hh
        have := (hL δ).mpr hh
        change t+T ≤ T at this
        linarith
      have heq : {z : Circle | t ≤ F z} = closedBall w (Real.sqrt L) := by
        ext z
        simp only [mem_ofPred_eq, mem_closedBall, hlevel]
        constructor
        · intro hh
          nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg L, dist_nonneg (x := z) (y := w)]
        · intro hh
          nlinarith [Real.sq_sqrt hLpos.le, sq_le_sq' (by linarith [dist_nonneg (x := z) (y := w), Real.sqrt_nonneg L]) hh]
      rw [heq]
      apply hball _ (Real.sqrt_pos.2 hLpos)
      nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg L]
  calc
    part b w r ≤ ∫ z, F z + T ∂b := by
      apply integral_mono (kint hr hr' w b) ((hFi b).add (integrable_const _))
      intro z
      dsimp [F]
      linarith [le_max_left (kernel r (dist z w)-T) 0]
    _ = (∫ z, F z ∂b) + T*b.real univ := by
      rw [integral_add (hFi b) (integrable_const _), integral_const, smul_eq_mul, mul_comm]
    _ ≤ part a w r + T*b.real univ := by
      gcongr
      apply hcomp.trans
      apply integral_mono (hFi a) (kint hr hr' w a)
      intro z
      exact max_le (sub_le_self _ ht0) (knonneg hr hr' _)


private noncomputable def arcMeasure : Measure Circle :=
  (volume.restrict (Icc (-Real.pi) (Real.pi+1))).map Circle.exp

private theorem arc_finite : IsFiniteMeasure arcMeasure := by
  unfold arcMeasure
  infer_instance

private theorem exp_dist (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x-y| := by
  have he : Circle.exp x = Circle.exp (x-y) * Circle.exp y := by
    rw [← Circle.exp_add, sub_add_cancel]
  change dist (Circle.exp x : ℂ) (Circle.exp y : ℂ) ≤ _
  rw [dist_eq_norm]
  rw [he, Circle.coe_mul, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one, Circle.coe_exp, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem arc_lower (w : Circle) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    1 ≤ part arcMeasure w r := by
  let θ := (w : ℂ).arg
  let I := Icc θ (θ+(1-r))
  let J := Icc (-Real.pi) (Real.pi+1)
  let f := fun x : ℝ => kernel r (dist (Circle.exp x) w)
  have hf : Continuous f := (kcont hr hr' w).comp Circle.exp.continuous
  have hsub : I ⊆ J := Icc_subset_Icc (Complex.neg_pi_lt_arg _).le (by
    dsimp [θ]; linarith [Complex.arg_le_pi (w : ℂ)])
  have hpos : 0 < 1-r := by linarith
  have hpoint (x : ℝ) (hx : x ∈ I) : 1/(1-r) ≤ f x := by
    have hw : Circle.exp θ = w := Circle.exp_arg w
    have hd : dist (Circle.exp x) w ≤ 1-r := by
      rw [← hw]
      apply (exp_dist x θ).trans
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    change 1/(1-r) ≤ (1-r^2)/((1-r)^2 + r * (dist (Circle.exp x) w)^2)
    rw [div_le_div_iff₀ hpos (kden hr hr' _)]
    have hs := mul_self_le_mul_self dist_nonneg hd
    nlinarith only [mul_le_mul_of_nonneg_left hs hr.le]
  calc
    1 = ∫ _ in I, (1/(1-r)) ∂volume := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
      field_simp
      ring
    _ ≤ ∫ x in I, f x ∂volume :=
      setIntegral_mono_on (integrable_const _) (hf.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hpoint
    _ ≤ ∫ x in J, f x ∂volume :=
      setIntegral_mono_set (hf.continuousOn.integrableOn_compact isCompact_Icc)
        (.of_forall fun x => knonneg hr hr' _) (Eventually.of_forall hsub)
    _ = part arcMeasure w r := by
      rw [part, arcMeasure, integral_map Circle.exp.continuous.aemeasurable
        (kcont hr hr' w).aestronglyMeasurable]


private theorem part_le_of_radial {a b : Measure Circle} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (h : ∀ w : Circle, Tendsto (fun r => part a w r - part b w r) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    a ≤ b := by
  let _ := arc_finite
  have approx (e : ℝ≥0) (he : 0 < e) : a ≤ b + e • arcMeasure := by
    by_contra hn
    let c := b + e • arcMeasure
    obtain ⟨w,δ,hδ,hballs⟩ := ball_domination hn
    have hk : Tendsto (fun r => kernel r δ * c.real univ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun r => kernel r δ * c.real univ) 1 := by
        unfold kernel
        exact ((by fun_prop : ContinuousAt (fun r : ℝ => 1-r^2) 1).div (by fun_prop)
          (by simp; positivity)).mul continuousAt_const
      simpa [kernel] using hc.continuousWithinAt.tendsto (s := Iio 1)
    have hlim := (h w).add hk
    have hh : (e : ℝ) ≤ 0 := by
      apply ge_of_tendsto (by simpa only [zero_add] using hlim)
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
      have hr0 := hr.1
      have hr1 := hr.2
      have hsum : part c w r = part b w r + (e : ℝ)* part arcMeasure w r := by
        unfold part c
        rw [integral_add_measure (kint hr0 hr1 w b) (kint hr0 hr1 w _),
          integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
      have hloc := local_kernel_bound hδ hballs hr0 hr1
      change part c w r ≤ part a w r + kernel r δ * c.real univ at hloc
      rw [hsum] at hloc
      have harc := mul_le_mul_of_nonneg_left (arc_lower w hr0 hr1) e.coe_nonneg
      linarith
    exact (show 0 < (e : ℝ) from he).not_ge hh
  apply Measure.le_iff.mpr
  intro s _
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change a.real s ≤ b.real s
  have ht : Tendsto (fun t : ℝ => b.real s + t * arcMeasure.real s) (𝓝[>] 0) (𝓝 (b.real s)) := by
    have hc : Continuous (fun t : ℝ => b.real s + t * arcMeasure.real s) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let e : ℝ≥0 := ⟨t,ht.le⟩
  have hs : a.real s ≤ (b+e • arcMeasure).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((approx e ht) s)
  rw [measureReal_add_apply (measure_ne_top b s) (measure_ne_top (e • arcMeasure) s),
    measureReal_nnreal_smul_apply] at hs
  exact hs

private theorem signed_zero {a : SignedMeasure Circle}
    (h : ∀ w : Circle, Tendsto (fun r => signedPart a w r) (𝓝[<] (1 : ℝ)) (𝓝 0)) : a = 0 := by
  have hp := part_le_of_radial (a := a.toJordanDecomposition.posPart)
    (b := a.toJordanDecomposition.negPart) h
  have hn : a.toJordanDecomposition.negPart ≤ a.toJordanDecomposition.posPart := by
    apply part_le_of_radial
    intro w
    simpa only [signedPart, neg_sub, neg_zero] using (h w).neg
  apply VectorMeasure.ext
  intro s hs
  rw [a.apply_eq_posPart_real_sub_negPart_real hs, le_antisymm hp hn, sub_self]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_407189.main := by
  intro μ h
  have hR : μ.re = 0 := signed_zero fun w => Complex.continuous_re.continuousAt.tendsto.comp (h w)
  have hI : μ.im = 0 := signed_zero fun w => Complex.continuous_im.continuousAt.tendsto.comp (h w)
  apply VectorMeasure.ext
  intro s hs
  apply Complex.ext
  · change μ.re s = 0
    rw [hR]
    rfl
  · change μ.im s = 0
    rw [hI]
    rfl
