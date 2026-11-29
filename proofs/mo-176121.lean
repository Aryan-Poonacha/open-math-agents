import OMAStatements.S_mo_176121

namespace EntropyEnvelope

open OMA.S_mo_176121

open Set MeasureTheory

private lemma supporting_line {d c : ℝ} {h : ℝ → ℝ} (hc : c ∈ Ioo 0 d)
    (hh : ConvexOn ℝ (Icc 0 d) h) :
    ∃ m : ℝ, ∀ x ∈ Icc 0 d, h c + m * (x - c) ≤ h x := by
  have hi : c ∈ interior (Icc 0 d) := by rwa [interior_Icc]
  refine ⟨derivWithin h (Ioi c) c, fun x hx => ?_⟩
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hs := (hh.slope_le_leftDeriv_of_mem_interior hx hi hlt).trans
        (hh.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · simp
  · have hs := hh.rightDeriv_le_slope_of_mem_interior hi hx hgt
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs
    linarith

private lemma bound_expectation {T : Type*} [MeasurableSpace T] (μ : ProbabilityMeasure T)
    {A B : T → ℝ} (hA : Integrable A (μ : Measure T)) (hB : Integrable B (μ : Measure T))
    {d c : ℝ} (hc : c ∈ Icc 0 d) (hD : ∀ p, A p ∈ Icc 0 d)
    (hmean : c ≤ ∫ p, A p ∂μ) {h : ℝ → ℝ} (hh : ConvexOn ℝ (Icc 0 d) h)
    (h0 : ∀ p, h 0 ≤ B p) (hp : ∀ p, h (A p) ≤ B p) : h c ≤ ∫ p, B p ∂μ := by
  have hz : h 0 ≤ ∫ p, B p ∂μ := by
    simpa using (integral_mono (μ := (μ : Measure T)) (integrable_const (h 0)) hB h0)
  rcases hc.1.eq_or_lt with he | hlo
  · simpa [← he] using hz
  rcases hc.2.eq_or_lt with he | hhi
  · subst d
    have hle : A ≤ᵐ[(μ : Measure T)] fun _ => c :=
      Filter.Eventually.of_forall fun p => (hD p).2
    have heq : ∫ p, A p ∂μ = ∫ _ : T, c ∂μ := by
      apply le_antisymm (integral_mono_ae hA (integrable_const c) hle)
      simpa using hmean
    have hae := (integral_eq_iff_of_ae_le hA (integrable_const c) hle).mp heq
    have hb : (fun _ : T => h c) ≤ᵐ[(μ : Measure T)] B := by
      filter_upwards [hae] with p he
      simpa only [← show A p = c from he] using hp p
    simpa using integral_mono_ae (integrable_const (h c)) hB hb
  obtain ⟨m, hm⟩ := supporting_line ⟨hlo,hhi⟩ hh
  by_cases hm0 : 0 ≤ m
  · have hpt : ∀ p, h c + m * (A p - c) ≤ B p :=
      fun p => (hm _ (hD p)).trans (hp p)
    have hs := integral_mono (μ := (μ : Measure T))
      ((integrable_const (h c)).add ((hA.sub (integrable_const c)).const_mul m)) hB hpt
    change (∫ p, h c + m * (A p - c) ∂μ) ≤ _ at hs
    have hd : Integrable (fun p => A p - c) (μ : Measure T) := hA.sub (integrable_const c)
    have hm' : Integrable (fun p => m * (A p - c)) (μ : Measure T) := hd.const_mul m
    rw [integral_add (integrable_const (h c)) hm', integral_const_mul,
      integral_sub hA (integrable_const c)] at hs
    simp only [integral_const, probReal_univ, one_smul] at hs
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hmean)]
  · have hz' := hm 0 ⟨le_rfl, hc.1.trans hc.2⟩
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm0) hc.1]

private lemma moments_mix {T : Type*} [MeasurableSpace T] (μ ν : ProbabilityMeasure T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ ρ : ProbabilityMeasure T, ∀ F : T → ℝ,
      Integrable F (μ : Measure T) → Integrable F (ν : Measure T) →
      (∫ p, F p ∂ρ) = a * (∫ p, F p ∂μ) + b * (∫ p, F p ∂ν) := by
  let M := ENNReal.ofReal a • (μ : Measure T) + ENNReal.ofReal b • (ν : Measure T)
  have hM : IsProbabilityMeasure M := by
    constructor
    simp [M, ← ENNReal.ofReal_add ha hb, hab]
  refine ⟨⟨M, hM⟩, fun F h₁ h₂ => ?_⟩
  change (∫ p, F p ∂(ENNReal.ofReal a • (μ : Measure T) + ENNReal.ofReal b • (ν : Measure T))) = _
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma least_cost {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {A B : T → ℝ} (hA : Continuous A) (hB : Continuous B) {c : ℝ}
    (hn : ∃ p, c ≤ A p) :
    IsLeast (B '' {p | c ≤ A p}) (sInf (B '' {p | c ≤ A p})) := by
  exact (((isClosed_le continuous_const hA).isCompact).image hB).isLeast_sInf
    (Set.Nonempty.image B hn)

private lemma mean_cont {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [CompactSpace T] [OpensMeasurableSpace T]
    {F : T → ℝ} (hF : Continuous F) :
    Continuous fun μ : ProbabilityMeasure T => ∫ p, F p ∂μ :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨F, hF⟩ : C(T, ℝ))

private lemma mean_int {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [CompactSpace T] [OpensMeasurableSpace T]
    {F : T → ℝ} (hF : Continuous F) (μ : ProbabilityMeasure T) : Integrable F (μ : Measure T) :=
  (BoundedContinuousFunction.mkOfCompact (⟨F, hF⟩ : C(T, ℝ))).integrable _

private theorem mean_envelope {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [CompactSpace T] [OpensMeasurableSpace T] [MeasurableSingletonClass T]
    [CompactSpace (ProbabilityMeasure T)] {A B : T → ℝ} (hA : Continuous A) (hB : Continuous B)
    {d : ℝ} (hD : ∀ p, A p ∈ Icc 0 d) (hu : ∃ p, A p = d) :
    let f := fun c => sInf (B '' {p | c ≤ A p})
    let EA := fun μ : ProbabilityMeasure T => ∫ p, A p ∂μ
    let EB := fun μ : ProbabilityMeasure T => ∫ p, B p ∂μ
    let g := fun c => sInf (EB '' {μ | c ≤ EA μ})
    ConvexOn ℝ (Icc 0 d) g ∧ (∀ c ∈ Icc 0 d, g c ≤ f c) ∧
      ∀ h : ℝ → ℝ, ConvexOn ℝ (Icc 0 d) h → (∀ c ∈ Icc 0 d, h c ≤ f c) →
        ∀ c ∈ Icc 0 d, h c ≤ g c := by
  classical
  intro f EA EB g
  obtain ⟨u, hu⟩ := hu
  let δ (p : T) : ProbabilityMeasure T := ⟨Measure.dirac p, inferInstance⟩
  have dirA (p : T) : EA (δ p) = A p := integral_dirac _ _
  have dirB (p : T) : EB (δ p) = B p := integral_dirac _ _
  have leastF (c : ℝ) (hc : c ∈ Icc 0 d) : IsLeast (B '' {p | c ≤ A p}) (f c) :=
    least_cost hA hB ⟨u, hu.symm ▸ hc.2⟩
  have leastG (c : ℝ) (hc : c ∈ Icc 0 d) : IsLeast (EB '' {μ | c ≤ EA μ}) (g c) :=
    least_cost (mean_cont hA) (mean_cont hB) ⟨δ u, by
      change c ≤ EA (δ u)
      rw [dirA, hu]
      exact hc.2⟩
  refine ⟨⟨convex_Icc .., ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨μ, hμ, ex⟩ := (leastG x hx).1
    obtain ⟨ν, hν, ey⟩ := (leastG y hy).1
    obtain ⟨ρ, hρ⟩ := moments_mix μ ν ha hb hab
    have eA : EA ρ = a * EA μ + b * EA ν := hρ _ (mean_int hA μ) (mean_int hA ν)
    have eB : EB ρ = a * EB μ + b * EB ν := hρ _ (mean_int hB μ) (mean_int hB ν)
    apply (leastG _ ((convex_Icc 0 d) hx hy ha hb hab)).2
    refine ⟨ρ, ?_, ?_⟩
    · change a * x + b * y ≤ EA ρ
      rw [eA]
      exact add_le_add (mul_le_mul_of_nonneg_left hμ ha) (mul_le_mul_of_nonneg_left hν hb)
    · simpa only [smul_eq_mul, ← ex, ← ey] using eB
  · intro c hc
    obtain ⟨p, hp, he⟩ := (leastF c hc).1
    exact (leastG c hc).2 ⟨δ p, by change c ≤ EA (δ p); rw [dirA]; exact hp, (dirB p).trans he⟩
  · intro h hh hminor c hc
    obtain ⟨μ, hμ, he⟩ := (leastG c hc).1
    rw [← he]
    have hd0 : 0 ∈ Icc (0 : ℝ) d := ⟨le_rfl, hc.1.trans hc.2⟩
    exact bound_expectation μ (mean_int hA μ) (mean_int hB μ) hc hD hμ hh
      (fun p => (hminor 0 hd0).trans ((leastF 0 hd0).2 ⟨p, (hD p).1, rfl⟩))
      (fun p => (hminor (A p) (hD p)).trans ((leastF _ (hD p)).2 ⟨p, show A p ≤ A p from le_rfl, rfl⟩))

private lemma entropy_range {α : Type*} [Fintype α] [Nonempty α] (p : stdSimplex ℝ α) :
    ent p.val ∈ Icc 0 (Real.log (Fintype.card α : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let k : ℝ := (Fintype.card α : ℝ)⁻¹
  have hk : 0 < k := inv_pos.mpr hN
  have hsum : (∑ _i : α, k) = 1 := by simp [k, hN.ne']
  have hlog : Real.negMulLog k = k * Real.log (Fintype.card α : ℝ) := by
    simp [Real.negMulLog, k]
  constructor
  · exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (p.property.1 i)
      (mem_Icc_of_mem_stdSimplex p.property i).2
  · have hJ := Real.concaveOn_negMulLog.le_map_sum
        (fun (_ : α) _ => hk.le) hsum (fun i _ => show p.val i ∈ Ici (0 : ℝ) from p.property.1 i)
    simp only [smul_eq_mul, ← Finset.mul_sum, p.property.2, mul_one, hlog] at hJ
    exact (mul_le_mul_iff_right₀ hk).mp hJ

private lemma entropy_max {α : Type*} [Fintype α] [Nonempty α] :
    ∃ p : stdSimplex ℝ α, ent p.val = Real.log (Fintype.card α : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  let k : ℝ := (Fintype.card α : ℝ)⁻¹
  have hsum : (∑ _i : α, k) = 1 := by simp [k, hN.ne']
  refine ⟨⟨fun _ => k, fun _ => inv_nonneg.mpr hN.le, hsum⟩, ?_⟩
  change (∑ _i : α, Real.negMulLog k) = _
  simp [Real.negMulLog, k, hN.ne']

end EntropyEnvelope

open MeasureTheory Set OMA.S_mo_176121 EntropyEnvelope

theorem OMA.solution : type_of% @OMA.S_mo_176121.main := by
  intro α β _ _ _ W
  have hA : Continuous (fun p : stdSimplex ℝ α => ent p.val) :=
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp
      ((continuous_apply i).comp continuous_subtype_val)
  have hB : Continuous (hOut W) :=
    continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun x _ => ((continuous_apply x).comp continuous_subtype_val).mul
        continuous_const)
  exact mean_envelope hA hB entropy_range entropy_max
