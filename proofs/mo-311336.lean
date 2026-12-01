import OMAStatements.S_mo_311336

open OMA.S_mo_311336 MeasureTheory Set Filter Topology NormedSpace
open scoped ENNReal

private theorem unitMass : μ univ = 1 := by simp [μ, Real.volume_Icc]

private instance : IsProbabilityMeasure μ := ⟨unitMass⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def fullPos (f : X p) : Prop := ∀ᵐ x ∂μ, 0 < f x

private theorem closedSpherePart : IsClosed (A p) := by
  change IsClosed ({f : X p | ‖f‖ = 1} ∩ {f : X p | (0 : X p) ≤ f})
  exact (isClosed_eq (continuous_norm (E := X p)) (continuous_const (y := (1 : ℝ)))).inter
    (isClosed_le (continuous_const (y := (0 : X p))) continuous_id)

private theorem positiveIsG : IsGδ {f : X p | fullPos f} := by
  let mass (f : X p) := μ {x | 0 < f x}
  have hop (r : ℝ≥0∞) : IsOpen {f : X p | r < mass f} := by
    rw [← isClosed_compl_iff]
    apply IsSeqClosed.isClosed
    intro u f hu hlim
    change ¬ r < mass f
    apply not_lt.mpr
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    let S (n : ℕ) := {x : ℝ | ∀ k ≥ n, 0 < u (φ k) x}
    have hS : Monotone S := fun _ _ h x hx k hk => hx k (h.trans hk)
    have hle : {x | 0 < f x} ≤ᵐ[μ] ⋃ n, S n := by
      filter_upwards [hφ] with x hx hfx
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hx.eventually (lt_mem_nhds hfx))
      exact mem_iUnion.mpr ⟨n, hn⟩
    calc
      mass f ≤ μ (⋃ n, S n) := measure_mono_ae hle
      _ = ⨆ n, μ (S n) := hS.measure_iUnion
      _ ≤ r := iSup_le fun n =>
        (measure_mono (show S n ⊆ {x | 0 < u (φ n) x} from fun x hx => hx n le_rfl)).trans
          (not_lt.mp (hu (φ n)))
  let Q := {q : ℚ // (Real.toNNReal q : ℝ≥0∞) < μ univ}
  have eqSets : {f : X p | fullPos f} = ⋂ q : Q, {f | (Real.toNNReal (q.val : ℝ) : ℝ≥0∞) < mass f} := by
    ext f
    change fullPos f ↔ _
    rw [fullPos, ae_iff_measure_eq (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable).nullMeasurableSet]
    change mass f = μ univ ↔ _
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hf q
      rw [hf]
      exact q.property
    · intro hall
      apply le_antisymm (measure_mono (subset_univ _))
      by_contra! hn
      obtain ⟨q, _, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hn
      exact hlo.asymm (hall ⟨q, hhi⟩)
  rw [eqSets]
  exact IsGδ.iInter_of_isOpen fun q => hop _

private theorem positiveDisjoint {f : X p} (hf : f ∈ A p) :
    f ∈ B p ↔ ¬ fullPos f := by
  constructor
  · rintro ⟨_, g, hg, hfg⟩ hpos
    have hzero : g = 0 := by
      apply Lp.ext
      filter_upwards [hpos, Lp.coeFn_inf f g, Lp.coeFn_zero ℝ p μ,
        (Lp.coeFn_nonneg g).mpr hg.2] with x hfx hi hz hgn
      rw [hfg, hz] at hi
      change 0 = min (f x) (g x) at hi
      change g x = (0 : X p) x
      rw [hz]
      exact le_antisymm (by by_contra! hp; exact (lt_min hfx hp).ne hi) hgn
    simpa [hzero] using hg.1
  · intro hneg
    let s := {x : ℝ | ¬ 0 < f x}
    have hs : MeasurableSet s := (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable).compl
    have hμs : μ s ≠ 0 := fun h => hneg (ae_iff.mpr h)
    let g : X p := indicatorConstLp p hs (measure_ne_top μ _) (1 : ℝ)
    have hgi : ⇑g =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have hgp : 0 < ‖g‖ := by
      change 0 < ‖indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)‖
      rw [norm_indicatorConstLp' (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hμs]
      have ht : 0 < μ.real s := ENNReal.toReal_pos hμs (measure_ne_top μ _)
      exact mul_pos (norm_pos_iff.mpr one_ne_zero) (Real.rpow_pos_of_pos ht _)
    let z := normalize g
    have hz : ⇑z =ᵐ[μ] (‖g‖⁻¹ • (⇑g : ℝ → ℝ)) := Lp.coeFn_smul _ _
    have hzn : ∀ᵐ x ∂μ, 0 ≤ z x := by
      filter_upwards [hz, hgi] with x hx hix
      rw [hx]
      change 0 ≤ ‖g‖⁻¹ * g x
      rw [hix]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
    refine ⟨hf, z, ⟨norm_normalize (norm_pos_iff.mp hgp), (Lp.coeFn_nonneg _).mp hzn⟩, Lp.ext ?_⟩
    filter_upwards [hz, hgi, Lp.coeFn_inf f z, Lp.coeFn_zero ℝ p μ,
      (Lp.coeFn_nonneg _).mpr hf.2, hzn] with x hx hix hi h0 hfx hzx
    rw [hi, h0]
    change min (f x) (z x) = 0
    change 0 ≤ f x at hfx
    by_cases hxs : x ∈ s
    · have : f x ≤ 0 := le_of_not_gt hxs
      simp [le_antisymm this hfx, hzx]
    · have : z x = 0 := by simpa [hix, indicator_of_notMem hxs] using hx
      rw [this, min_eq_right hfx]

private theorem denseNormalized (P : Prop → Prop)
    (near : ∀ f ∈ A p, ∀ d : ℝ, 0 < d → ∃ g : X p, dist g f < d ∧ 0 ≤ g ∧ P (fullPos g)) :
    Dense {f : A p | P (fullPos f.val)} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  have hnorm : ‖f.val‖ = 1 := f.property.1
  have hcont : ContinuousAt (normalize : X p → X p) f.val :=
    (continuous_norm.continuousAt.inv₀ (by rw [hnorm]; norm_num)).smul continuous_id.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨g, hgf, hg, hP⟩ := near f.val f.property (min δ 1) (lt_min hδ one_pos)
  have hgn : g ≠ 0 := by
    rintro rfl
    have := hgf.trans_le (min_le_right _ _)
    simp [hnorm] at this
  have hc : 0 < ‖g‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hgn)
  have hsm : ∀ᵐ x ∂μ, normalize g x = ‖g‖⁻¹ * g x := Lp.coeFn_smul _ _
  have hnpos : 0 ≤ normalize g := (Lp.coeFn_nonneg _).mp (by
    filter_upwards [hsm, (Lp.coeFn_nonneg _).mpr hg] with x hx hgnn
    exact hx.ge.trans' (mul_nonneg hc.le hgnn))
  have heq : fullPos (normalize g) ↔ fullPos g := by
    apply eventually_congr
    filter_upwards [hsm] with x hx
    rw [hx, mul_pos_iff_of_pos_left hc]
  refine ⟨⟨normalize g, norm_normalize hgn, hnpos⟩, ?_, ?_⟩
  · change dist (normalize g) f.val < ε
    simpa [normalize_eq_self_of_norm_eq_one hnorm] using hclose (hgf.trans_le (min_le_left _ _))
  · change P (fullPos (normalize g))
    rwa [heq]

private theorem strictDense : Dense {f : A p | fullPos f.val} := by
  apply denseNormalized id
  intro f hf d hd
  let c : X p := Lp.const p μ (d/2)
  have hcn : ‖c‖ < d := by
    have hbound := Lp.norm_const_le p μ (d/2)
    have hle : ‖c‖ ≤ d/2 := by simpa [measureReal_def, Real.norm_eq_abs, abs_of_pos hd] using hbound
    exact hle.trans_lt (half_lt_self hd)
  have hp : fullPos (f+c) := by
    filter_upwards [Lp.coeFn_add f c, Lp.coeFn_const p μ (d/2), (Lp.coeFn_nonneg _).mpr hf.2] with x ha hc hx
    change (f+c) x = f x + c x at ha
    change c x = d/2 at hc
    change 0 ≤ f x at hx
    rw [ha, hc]
    linarith
  refine ⟨f+c, by simpa [dist_eq_norm] using hcn, ?_, hp⟩
  exact (Lp.coeFn_nonneg _).mp (hp.mono fun x hx => hx.le)

private theorem zeroDense (hp : p ≠ ⊤) : Dense {f : A p | ¬ fullPos f.val} := by
  apply denseNormalized Not
  intro f hf d hd
  obtain ⟨δ, hδ, hsmall⟩ := (Lp.memLp f).eLpNorm_indicator_le Fact.out hp (half_pos hd)
  let t := min 1 δ
  let s := Icc (0 : ℝ) t
  have ht : 0 < t := lt_min one_pos hδ
  have hsub : s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_left ..)
  have hs : MeasurableSet s := measurableSet_Icc
  have hm : μ s = ENNReal.ofReal t := by
    rw [μ, Measure.restrict_apply hs, inter_eq_left.mpr hsub, Real.volume_Icc, sub_zero]
  have hv := (Lp.memLp f).indicator hs
  let v := hv.toLp (s.indicator f)
  have hvn : ‖v‖ ≤ d/2 := by
    rw [show ‖v‖ = _ from Lp.norm_toLp _ hv]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall s hs (hm.trans_le
      (ENNReal.ofReal_le_ofReal (min_le_right ..))))).trans_eq (ENNReal.toReal_ofReal (half_pos hd).le)
  have hvae : ⇑v =ᵐ[μ] s.indicator f := hv.coeFn_toLp
  have hcut : ∀ᵐ x ∂μ, (f - v : X p) x = if x ∈ s then 0 else f x := by
    filter_upwards [Lp.coeFn_sub f v, hvae] with x hx hy
    change (f-v : X p) x = f x - v x at hx
    rw [hx, hy]
    by_cases hxs : x ∈ s <;> simp [hxs]
  refine ⟨f-v, ?_, (Lp.coeFn_nonneg _).mp ?_, ?_⟩
  · simpa [dist_eq_norm] using hvn.trans_lt (half_lt_self hd)
  · filter_upwards [hcut, (Lp.coeFn_nonneg _).mpr hf.2] with x hx hfx
    change 0 ≤ (f-v : X p) x
    rw [hx]
    split_ifs <;> first | exact le_rfl | exact hfx
  · intro hpos
    have hev : ∀ᵐ x ∂μ, x ∉ s := by
      filter_upwards [hpos, hcut] with x hx hy hxs
      change 0 < (f-v : X p) x at hx
      rw [hy, if_pos hxs] at hx
      exact hx.false
    have hnull : μ s = 0 := by simpa using ae_iff.mp hev
    exact (ENNReal.ofReal_pos.mpr ht).ne' (hm.symm.trans hnull)

theorem OMA.solution : type_of% @OMA.S_mo_311336.main := by
  intro p _ hp
  have hA := closedSpherePart (p := p)
  let G := {f : X p | fullPos f}
  have heq : A p \ B p = A p ∩ G := by
    ext f
    change (f ∈ A p ∧ f ∉ B p) ↔ (f ∈ A p ∧ fullPos f)
    by_cases hf : f ∈ A p
    · simp [hf, positiveDisjoint hf]
    · simp [hf]
  have hbc : (B p)ᶜ = (A p)ᶜ ∪ G := by
    ext f
    by_cases hf : f ∈ A p
    · simp [hf, positiveDisjoint hf, G]
    · have hn : f ∉ B p := fun h => hf h.1
      simp [hf, hn]
  have hG := positiveIsG (p := p)
  have hC : IsGδ (A p \ B p) := heq ▸ (hA.isGδ.inter hG)
  have hfull : ∀ᵐ x ∂μ, 0 ≤ (Lp.const p μ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_const p μ (1 : ℝ)] with x hx
    rw [hx]
    exact zero_le_one
  have hone : Lp.const p μ (1 : ℝ) ∈ A p := by
    refine ⟨?_, (Lp.coeFn_nonneg _).mp hfull⟩
    rw [Lp.norm_const' p μ (1 : ℝ) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp]
    simp [measureReal_def]
  let _ : Nonempty (A p) := ⟨⟨_, hone⟩⟩
  let _ : CompleteSpace (A p) := completeSpace_coe_iff_isComplete.mpr hA.isComplete
  have hnot : ¬ IsGδ {f : A p | ¬ fullPos f.val} := by
    intro hn
    have hd := Dense.inter_of_Gδ hn (IsGδ.preimage (f := fun f : A p => f.val) continuous_subtype_val hG)
      (zeroDense hp) strictDense
    obtain ⟨f, hf, hg⟩ := hd.nonempty
    exact hf hg
  refine ⟨hbc ▸ hA.isOpen_compl.isGδ.union hG, ?_, hC, ?_⟩
  · intro hb
    apply hnot
    convert IsGδ.preimage (f := fun f : A p => f.val) continuous_subtype_val hb using 1
    ext f
    exact (positiveDisjoint f.property).symm
  · intro hc
    apply hnot
    convert IsGδ.preimage (f := fun f : A p => f.val) continuous_subtype_val hc using 1
    ext f
    simp [heq, G]
