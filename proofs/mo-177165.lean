import OMAStatements.S_mo_177165

open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal Interval

private theorem staircase :
    ∃ (F : ℝ → ℝ) (U : Set ℝ), Continuous F ∧ Dense U ∧
      (∀ x ∈ U, ∀ᶠ y in 𝓝 x, F y = F x) ∧ F 1 ≠ F 0 := by
  have hnull := (countable_range (fun q : ℚ => (q : ℝ))).measure_zero (μ := volume)
  obtain ⟨U, hQU, ho, hsmall⟩ := (range (fun q : ℚ => (q : ℝ))).exists_isOpen_lt_of_lt
    (μ := volume) 1 (by rw [hnull]; exact zero_lt_one)
  let μ := volume.restrict Uᶜ
  let F (x : ℝ) := ∫ _ in (0 : ℝ)..x, (1 : ℝ) ∂μ
  have hi (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) μ a b := intervalIntegrable_const
  refine ⟨F, U, intervalIntegral.continuous_primitive hi 0, Rat.denseRange_cast.mono hQU, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    filter_upwards [Ioo_mem_nhds hxab.1 hxab.2] with y hy
    have hz : (∫ _ in x..y, (1 : ℝ) ∂μ) = 0 := by
      apply intervalIntegral.integral_zero_ae
      filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet.compl] with s hs hxy
      exact (hs (hab (ordConnected_Ioo.uIcc_subset hxab hy (uIoc_subset_uIcc hxy)))).elim
    simpa [F, hz] using (intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)).symm
  · let I := Ioc (0 : ℝ) 1
    have hvol : volume I = 1 := by simp [I, Real.volume_Ioc]
    have hI : MeasurableSet I := measurableSet_Ioc
    have hn : μ I ≠ 0 := by
      intro h
      have he : volume (I \ U) = 0 := by
        simpa only [μ, Measure.restrict_apply hI, sdiff_eq] using h
      have hsplit := measure_sdiff_add_inter (μ := volume) I ho.measurableSet
      rw [he, zero_add, hvol] at hsplit
      exact hsmall.not_ge (hsplit ▸ measure_mono (μ := volume) (inter_subset_right : I ∩ U ⊆ U))
    have ht : μ I < ⊤ := (Measure.restrict_le_self I).trans_lt (hvol ▸ ENNReal.one_lt_top)
    have hp : 0 < μ.real I := ENNReal.toReal_pos hn ht.ne
    simpa [F, intervalIntegral.integral_const', Ioc_eq_empty_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      using hp.ne'

private theorem smoothFlat {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℝ M] [ChartedSpace ℝ N] (f : M → N)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) {U : Set M} (hd : Dense U)
    (hU : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := chartAt ℝ x
  let d := chartAt ℝ (f x)
  let g := d ∘ f ∘ e.symm
  have hx : x ∈ e.source := mem_chart_source _ _
  have hfx : f x ∈ d.source := mem_chart_source _ _
  have hs : ContDiffAt ℝ 1 g (e x) := by
    have h := (contMDiffAt_iff.mp (hf x)).2.of_le (show (1 : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat) by decide)
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id,
      contDiffWithinAt_univ, g, d, e] using h
  have hev := (hs.eventually (by decide)).and (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hev
  let B := ball (e x) r
  have hBdiff : ContDiffOn ℝ 1 g B := fun z hz => (hB hz).1.contDiffWithinAt
  have hzder (y : ℝ) (hy : y ∈ B) : fderiv ℝ g y = 0 := by
    have hy' := (hB hy).2
    have hfreq : ∃ᶠ z in 𝓝 y, e.symm z ∈ U := by
      rw [← frequently_map, e.symm.map_nhds_eq hy']
      exact mem_closure_iff_frequently.mp (hd _)
    have hzero : ∃ᶠ z in 𝓝 y, fderiv ℝ g z = 0 := by
      apply (hfreq.and_eventually (e.open_target.mem_nhds hy')).mono
      rintro z ⟨hzU, hz⟩
      have heq : g =ᶠ[𝓝 z] fun _ => g z :=
        ((e.continuousAt_symm hz).eventually (hU _ hzU)).mono (fun _ h => congrArg d h)
      simpa only [fderiv_const_apply] using heq.fderiv_eq (𝕜 := ℝ)
    exact tendsto_nhds_unique_of_frequently_eq
      ((hBdiff.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
        (isOpen_ball.mem_nhds hy)) tendsto_const_nhds hzero
  have hconst (z : ℝ) (hz : z ∈ B) : g z = g (e x) := by
    apply (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero
      (hBdiff.differentiableOn (by decide)) _ hz (mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw, hzder _ hw]
  filter_upwards [(e.continuousAt hx).eventually (ball_mem_nhds (e x) hr),
      e.eventually_left_inverse hx, hf.continuous.continuousAt.eventually (d.open_source.mem_nhds hfx)]
    with z hz he hd'
  apply d.injOn hd' hfx
  simpa only [g, Function.comp_apply, he, e.left_inv hx] using hconst (e z) hz

theorem OMA.solution : type_of% @OMA.S_mo_177165.main := by
  intro H
  obtain ⟨f, U, hc, hd, hU, hneq⟩ := staircase
  have hstd : ∃ _c : ChartedSpace ℝ ℝ, IsManifold 𝓘(ℝ, ℝ) ∞ ℝ := ⟨inferInstance, inferInstance⟩
  obtain ⟨c, d, _, _, hf⟩ := H ℝ ℝ ℝ hstd hstd f hc
  have h := @smoothFlat ℝ ℝ _ _ c d f hf U hd hU
  exact hneq (h.apply_eq_of_preconnectedSpace 1 0)
