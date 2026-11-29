import OMAStatements.S_mo_363116

namespace AtomicLp
open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
instance : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
noncomputable def tag (x : ℝ) := ⌊x⁻¹⌋₊ - 1
def atom (j : ℕ) := tag ⁻¹' {j}
noncomputable abbrev sigma := MeasurableSpace.comap tag (inferInstance : MeasurableSpace ℕ)
theorem tag_meas : Measurable tag := by unfold tag; fun_prop
theorem hsigma : sigma ≤ (inferInstance : MeasurableSpace ℝ) := measurable_iff_comap_le.mp tag_meas
theorem atom_meas (j : ℕ) : MeasurableSet[sigma] (atom j) :=
  ⟨{j}, measurableSet_singleton j, rfl⟩
theorem mass_pos (j : ℕ) : 0 < μ (atom j) := by
  let a : ℝ := (j:ℝ)+1
  let b : ℝ := (j:ℝ)+2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hsub : Ioo b⁻¹ a⁻¹ ⊆ atom j ∩ Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨hlo,hhi⟩ := hx
    have hx : 0 < x := (inv_pos.mpr hb).trans hlo
    have low : a < x⁻¹ := (lt_inv_comm₀ ha hx).mpr hhi
    have high : x⁻¹ < b := (inv_lt_comm₀ hx hb).mpr hlo
    have he : ⌊x⁻¹⌋₊ = j+1 := (Nat.floor_eq_iff (inv_nonneg.mpr hx.le)).mpr (by
      push_cast
      exact ⟨low.le, by dsimp [a,b] at *; linarith⟩)
    refine ⟨?_, hx.le, ?_⟩
    · change ⌊x⁻¹⌋₊-1 = j
      simp [he]
    · exact hhi.le.trans (inv_le_one_of_one_le₀ (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]))
  rw [Measure.restrict_apply (hsigma _ (atom_meas j))]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr (inv_lt_inv₀ hb ha |>.mpr hab)

noncomputable abbrev V (p : ℝ≥0∞) := lpMeas ℝ ℝ sigma p μ
noncomputable def atomVector (p : ℝ≥0∞) (j : ℕ) : V p :=
  ⟨indicatorConstLp p (hsigma _ (atom_meas j)) (measure_ne_top _ _) (1:ℝ),
    mem_lpMeas_indicatorConstLp hsigma (atom_meas j) _⟩

theorem infinite_dim (p : ℝ≥0∞) [Fact (1 ≤ p)] : ¬ FiniteDimensional ℝ (V p) := by
  classical
  have hLI : LinearIndependent ℝ (atomVector p) := by
    apply LinearIndependent.of_comp (V p).subtype
    apply linearIndependent_iff'.mpr
    intro s c h j hj
    let v : ℕ → Lp ℝ p μ := fun i => (atomVector p i).val
    change ∑ i ∈ s, c i • v i = 0 at h
    have hv (i : ℕ) : ⇑(c i • v i) =ᵐ[μ] fun x => c i * ((atom i).indicator (fun _ => (1:ℝ)) x) := by
      filter_upwards [Lp.coeFn_smul (c i) (v i),
        (indicatorConstLp_coeFn (hs := hsigma _ (atom_meas i)) (hμs := measure_ne_top μ (atom i)) : ⇑(v i) =ᵐ[μ] (atom i).indicator (fun _ => (1:ℝ)))] with x hx hy
      change (c i • v i) x = c i * (v i) x at hx
      exact hx.trans (congrArg (c i * ·) hy)
    have hall := ae_all_iff.mpr hv
    have he := Lp.coeFn_fun_finsetSum s (fun i => c i • v i)
    rw [h] at he
    have hz : ∀ᵐ x ∂μ, ∑ i ∈ s, c i * ((atom i).indicator (fun _ => (1:ℝ)) x) = 0 := by
      filter_upwards [hall, he, (Lp.coeFn_zero ℝ p μ)] with x hv' he' hz'
      change (0 : Lp ℝ p μ) x = ∑ i ∈ s, (c i • v i) x at he'
      simpa only [hv', hz', Pi.zero_apply] using he'.symm
    obtain ⟨x,hx,hval⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (mass_pos j).ne' (ae_restrict_of_ae hz)
    change tag x = j at hx
    simpa [atom, Set.indicator, hx, Finset.sum_ite_eq', hj] using hval
  intro h
  let := hLI.finite
  exact _root_.not_finite ℕ

noncomputable def B (p : ℝ≥0∞) (j : ℕ) : ℝ := 1 / ((μ (atom j)).toReal ^ (1 / p.toReal))

theorem rep_bounded {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (f : Lp ℝ p μ) (hf : f ∈ V p) (hball : ‖f‖ ≤ 1) :
    ∃ c : ℕ → ℝ, (⇑f =ᵐ[μ] c ∘ tag) ∧ ∀ j, |c j| ≤ B p j := by
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  obtain ⟨c,_,rfl⟩ := hg.exists_eq_measurable_comp
  refine ⟨c, he, fun j => ?_⟩
  have eq : (atom j).indicator (c ∘ tag) = (atom j).indicator (fun _ => c j) := by
    apply indicator_congr
    intro x hx
    change tag x = j at hx
    simp [hx]
  have hi := eLpNorm_indicator_le (p := p) (μ := μ) (s := atom j) (c ∘ tag)
  rw [eq, eLpNorm_indicator_const (hsigma _ (atom_meas j)) hp0 hpt, ←eLpNorm_congr_ae he] at hi
  have hfin := Lp.eLpNorm_ne_top f
  have hr := ENNReal.toReal_mono hfin hi
  rw [← Lp.norm_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hr
  have hw := Real.rpow_pos_of_pos (ENNReal.toReal_pos (mass_pos j).ne' (measure_ne_top _ _)) (1/p.toReal)
  apply (le_div_iff₀ hw).mpr
  simpa using hr.trans hball

end AtomicLp

open AtomicLp MeasureTheory Filter Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_363116.main := by
  intro p inst hp hpt
  refine ⟨V p, isClosed_aestronglyMeasurable hsigma, infinite_dim p, ?_⟩
  intro f hf
  choose c hc hB using fun n => rep_bounded (zero_lt_one.trans hp).ne' hpt (f n) (hf n).1 (hf n).2
  let K := univ.pi (fun j => Icc (-B p j) (B p j))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨a,_,φ,hφ,hlim⟩ := hK.tendsto_subseq (x := c) (fun n j _ => abs_le.mp (hB n j))
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 ((a ∘ tag) x)) := by
    filter_upwards [ae_all_iff.mpr hc] with x hx
    have heq (k) : f (φ k) x = c (φ k) (tag x) := hx (φ k)
    simp_rw [heq]
    exact tendsto_pi_nhds.mp hlim (tag x)
  have hm : StronglyMeasurable[sigma] (a ∘ tag) :=
    (Measurable.of_discrete (f := a)).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hbound : eLpNorm (a ∘ tag) p μ ≤ 1 := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f := fun k => ⇑(f (φ k))) _
      (fun k => Lp.aestronglyMeasurable _) hAE
    apply Eventually.of_forall
    intro k
    rw [←Lp.enorm_def, ← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (hf (φ k)).2
  have hmem : MemLp (a ∘ tag) p μ := ⟨(hm.mono hsigma).aestronglyMeasurable, hbound.trans_lt ENNReal.one_lt_top⟩
  let g := hmem.toLp (a ∘ tag)
  have hg : ⇑g =ᵐ[μ] a ∘ tag := hmem.coeFn_toLp
  refine ⟨g, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm,hg⟩, ?_, φ, hφ, ?_⟩
  · change ‖hmem.toLp _‖ ≤ 1
    rw [Lp.norm_toLp]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hbound
  · apply tendstoInMeasure_of_tendsto_ae (fun _ => Lp.aestronglyMeasurable _)
    filter_upwards [hg, hAE] with x hx h
    simpa only [hx] using h
