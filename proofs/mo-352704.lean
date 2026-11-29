import OMAStatements.S_mo_352704

open OMA.S_mo_352704 Set Topology Filter Metric

variable {X : Type*} [TopologicalSpace X]

private theorem finiteNet {K : Set (Functions X)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ t : Set (Functions X), t.Finite ∧ t ⊆ K ∧ ∀ f ∈ K, ∃ g ∈ t, dist f g < r := by
  obtain ⟨t, htK, ht, hcov⟩ := finite_approx_of_totallyBounded hK.totallyBounded r hr
  refine ⟨t, ht, htK, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hcov hf)
  obtain ⟨hgt, hfg⟩ := mem_iUnion.mp hg
  exact ⟨g, hgt, hfg⟩

private theorem evalBound (f g : Functions X) (x : X) : dist (f x) (g x) ≤ dist f g :=
  BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x

private theorem compactEnvelope {K : Set (Functions X)} (hK : IsCompact K) (hne : K.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ f ∈ K, ‖f‖ ≤ r) :
    ∃ h : Functions X, ‖h‖ ≤ r ∧ ∀ f ∈ K, ∀ x, |f x| ≤ h x := by
  let G (x : X) := sSup ((fun f : Functions X => |f x|) '' K)
  have heval : Continuous (fun z : X × Functions X => |z.2 z.1|) := by
    have he : Continuous (fun z : X × Functions X => z.2.toBCF) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_snd
    exact (he.eval continuous_fst).abs
  have hG : Continuous G := hK.continuous_sSup (f := fun x (f : Functions X) => |f x|) heval
  have hmax (x : X) : ∃ g ∈ K, G x = |g x| ∧ ∀ f ∈ K, |f x| ≤ |g x| :=
    hK.exists_sSup_image_eq_and_ge hne (heval.comp (Continuous.prodMk_right x)).continuousOn
  have hzero : Tendsto G (cocompact X) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨t, ht, _, hnet⟩ := finiteNet hK hhalf
    have hall : ∀ᶠ x in cocompact X, ∀ f ∈ t, dist (f x) 0 < ε/2 :=
      (eventually_all_finite ht).mpr (fun f _ => Metric.tendsto_nhds.mp (zero_at_infty f) _ hhalf)
    filter_upwards [hall] with x hx
    obtain ⟨f, hf, hfx, _⟩ := hmax x
    obtain ⟨g, hg, hfg⟩ := hnet f hf
    have hx' := (dist_triangle (f x) (g x) 0).trans_lt
      (add_lt_add ((evalBound f g x).trans_lt hfg) (hx g hg))
    simpa [hfx, Real.dist_eq] using hx'
  let h : Functions X := ⟨⟨G, hG⟩, hzero⟩
  refine ⟨h, ?_, ?_⟩
  · apply (BoundedContinuousFunction.norm_le (f := h.toBCF) hr).mpr
    intro x
    obtain ⟨f, hf, hfx, _⟩ := hmax x
    change |G x| ≤ r
    rw [hfx, abs_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm f.toBCF x).trans (hbound f hf)
  · intro f hf x
    obtain ⟨g, _, hg, hfg⟩ := hmax x
    change |f x| ≤ G x
    exact (hfg f hf).trans_eq hg.symm

private theorem posDom {f h : Functions X} (μ : PositiveDual X)
    (hh : ∀ x, |f x| ≤ h x) : |μ.val f| ≤ μ.val h := by
  have hp := μ.property (h + f) (fun x => by
    change 0 ≤ h x + f x
    linarith [(abs_le.mp (hh x)).1])
  have hm := μ.property (h - f) (fun x => by
    change 0 ≤ h x - f x
    linarith [(abs_le.mp (hh x)).2])
  rw [map_add] at hp
  rw [map_sub] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem compactConv {ι : Type*} {p : Filter ι} (u : ι → PositiveDual X) (μ : PositiveDual X)
    (hu : ∀ f : Functions X, Tendsto (fun i => (u i).val f) p (𝓝 (μ.val f))) :
    Tendsto (fun i => asMap (u i)) p (𝓝 (asMap μ)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let r := ε / (6 * (‖μ.val‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : ‖μ.val‖ * r < ε/6 := by
    have hh : (6 * (‖μ.val‖ + 1)) * r = ε := by
      dsimp [r]
      field_simp
    nlinarith
  let D := (fun z : Functions X × Functions X => z.1 - z.2) '' (K ×ˢ K) ∩ closedBall 0 r
  have hD : IsCompact D := ((hK.prod hK).image (continuous_fst.sub continuous_snd)).inter_right isClosed_closedBall
  have hmem {f g : Functions X} (hf : f ∈ K) (hg : g ∈ K) (hfg : dist f g ≤ r) : f - g ∈ D := by
    exact ⟨⟨(f,g), ⟨hf,hg⟩, rfl⟩, by simpa [mem_closedBall, dist_eq_norm] using hfg⟩
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨h, hh, hmaj⟩ := compactEnvelope hD
    ⟨_, hmem hf₀ hf₀ (by simpa using hr.le)⟩ hr.le
    (fun f hf => by simpa [mem_closedBall] using hf.2)
  have hμh : μ.val h < ε/6 := calc
    μ.val h ≤ ‖μ.val h‖ := le_abs_self _
    _ ≤ ‖μ.val‖ * ‖h‖ := μ.val.le_opNorm h
    _ ≤ ‖μ.val‖ * r := mul_le_mul_of_nonneg_left hh (norm_nonneg μ.val)
    _ < ε/6 := hsmall
  obtain ⟨t, ht, htK, hnet⟩ := finiteNet hK hr
  have htst (f : Functions X) : ∀ᶠ i in p, |(u i).val f - μ.val f| < ε/3 :=
    Metric.tendsto_nhds.mp (hu f) _ (by positivity)
  filter_upwards [(eventually_all_finite ht).mpr (fun f _ => htst f), htst h] with i hi hih f hf
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  have hd := hmaj (f - g) (hmem hf (htK hg) hfg.le)
  have hp := posDom (u i) hd
  have hq := posDom μ hd
  rw [map_sub] at hp hq
  have hi' := abs_lt.mp (hi g hg)
  have hih' := abs_lt.mp hih
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  change |μ.val f - (u i).val f| < ε
  exact abs_lt.mpr ⟨by linarith [hp'.1, hq'.2, hi'.2, hih'.2], by linarith [hp'.2, hq'.1, hi'.1, hih'.2]⟩

theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  intro X _ _ _
  let point (μ : PositiveDual X) (f : Functions X) := μ.val f
  apply le_antisymm
  · let _ : TopologicalSpace (PositiveDual X) := TopologicalSpace.induced point inferInstance
    apply continuous_iff_le_induced.mp
    apply continuous_iff_continuousAt.mpr
    intro μ
    have hp : Continuous point := continuous_induced_dom
    exact compactConv id μ (fun f => ((continuous_apply f).comp hp).continuousAt)
  · let _ : TopologicalSpace (PositiveDual X) := TopologicalSpace.induced asMap inferInstance
    apply continuous_iff_le_induced.mp
    apply continuous_pi
    intro f
    have hc : Continuous (asMap (X := X)) := continuous_induced_dom
    exact (continuous_eval_const (F := ContinuousMap (Functions X) ℝ) f).comp hc
