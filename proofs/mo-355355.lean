import OMAStatements.S_mo_355355
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal MeasureTheory

namespace LevelSets

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

lemma small_cover {A : Set E} {q : ℝ} (hq : 0 < q) (hA : μH[q] A = 0)
    {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ U : ℕ → Set E, A ⊆ ⋃ j, U j ∧ (∀ j, ediam (U j) ≤ r) ∧
      (∑' j, ediam (U j) ^ q) < 1 := by
  rw [Measure.hausdorffMeasure_apply] at hA
  have h := (le_iSup₂_of_le r hr le_rfl).trans_lt (hA.trans_lt zero_lt_one)
  simp only [iInf_lt_iff] at h
  obtain ⟨U, hc, hd, hcost⟩ := h
  refine ⟨U, hc, hd, ?_⟩
  apply lt_of_le_of_lt _ hcost
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hn : (U j).Nonempty
  · exact le_iSup_of_le hn le_rfl
  · simp [Set.not_nonempty_iff_eq_empty.mp hn, ENNReal.zero_rpow_of_pos hq]

/-- A cover at ambient exponent s+1 bounds the average s-cost of the induced
covers of level sets. Fatou's lemma lets their diameters tend to zero. -/
lemma slice_upper {A : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f A)
    (s : ℝ≥0) (hs : 0 < s) (hA : μH[(s : ℝ)+1] A = 0) :
    ∀ᵐ t : ℝ, dimH (A ∩ f ⁻¹' {t}) ≤ s := by
  classical
  obtain ⟨r,-,hr,hr0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose U hcover hdiam hcost using fun m ↦
    small_cover (show 0 < (s : ℝ)+1 by positivity) hA (hr m).1
  let V m j := A ∩ U m j
  let D m j := ediam (U m j)
  let J m j := closure (f '' V m j)
  let w (m j : ℕ) := (J m j).indicator (fun _ : ℝ ↦ (D m j) ^ (s : ℝ))
  let W (m : ℕ) (t : ℝ) := ∑' j, w m j t
  have hw (m j : ℕ) : Measurable (w m j) := measurable_const.indicator isClosed_closure.measurableSet
  have hW (m : ℕ) : Measurable (W m) := Measurable.tsum (hw m)
  have hc (m j : ℕ) : volume (J m j) ≤ K * D m j := by
    apply (Real.volume_le_diam _).trans
    rw [ediam_closure]
    apply ediam_image_le_iff.mpr
    intro x hx y hy
    exact hf.edist_le_mul_of_le hx.1 hy.1 (edist_le_ediam_of_mem hx.2 hy.2)
  have hI (m : ℕ) : (∫⁻ t, W m t) ≤ K := by
    rw [show (∫⁻ t, W m t) = ∑' j, ∫⁻ t, w m j t from
      lintegral_tsum (fun j ↦ (hw m j).aemeasurable)]
    calc
      _ ≤ ∑' j, (K : ℝ≥0∞) * (D m j) ^ ((s : ℝ)+1) := by
        apply ENNReal.tsum_le_tsum
        intro j
        dsimp only [w]
        rw [lintegral_indicator_const isClosed_closure.measurableSet]
        have hp : D m j ^ ((s : ℝ)+1) = D m j ^ (s : ℝ) * D m j := by
          simpa only [ENNReal.rpow_one] using ENNReal.rpow_add_of_nonneg (x := D m j) (s : ℝ) 1 s.property zero_le_one
        rw [hp]
        calc
          _ ≤ D m j ^ (s : ℝ) * (K * D m j) := by gcongr; exact hc m j
          _ = _ := by ac_rfl
      _ = K * ∑' j, (D m j) ^ ((s : ℝ)+1) := ENNReal.tsum_mul_left
      _ ≤ K * (1 : ℝ≥0∞) := by gcongr; exact (hcost m).le
      _ = K := mul_one _
  have hfin : (∫⁻ t, liminf (fun m ↦ W m t) atTop) < ∞ := by
    apply lt_of_le_of_lt (lintegral_liminf_le hW)
    exact (liminf_le_of_frequently_le' (.of_forall hI)).trans_lt ENNReal.coe_lt_top
  filter_upwards [ae_lt_top (Measurable.liminf hW) hfin.ne] with t ht
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_top_of_le_ne_top ht.ne
  let B (m j : ℕ) := if t ∈ J m j then V m j else ∅
  have hd (m j : ℕ) : ediam (B m j) ≤ r m := by
    apply (ediam_mono (t := U m j) ?_).trans (hdiam m j)
    simp only [B]; split
    · exact inter_subset_right
    · exact empty_subset _
  have hcov (m : ℕ) : A ∩ f ⁻¹' {t} ⊆ ⋃ j, B m j := by
    rintro x ⟨hx, hxt⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover m hx)
    have hv : x ∈ V m j := ⟨hx,hj⟩
    have hJ : t ∈ J m j := subset_closure ⟨x,hv,hxt⟩
    exact mem_iUnion.mpr ⟨j, by simpa [B,hJ] using hv⟩
  apply (Measure.hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ ↦ ℕ) (s : ℝ) _ r hr0 B
    (.of_forall hd) (.of_forall hcov)).trans
  apply Filter.liminf_le_liminf (.of_forall fun m ↦ ENNReal.tsum_le_tsum fun j ↦ ?_)
  by_cases hj : t ∈ J m j
  · simpa [B,w,hj,D] using ENNReal.rpow_le_rpow (ediam_mono (inter_subset_right : V m j ⊆ U m j)) s.property
  · simp [B,w,hj,ENNReal.zero_rpow_of_pos (show (0 : ℝ) < s from hs)]

end LevelSets

namespace LevelSets

open Module

lemma all_upper {n : ℕ} {f : EuclideanSpace ℝ (Fin (n+1)) → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ t : ℝ, dimH (f ⁻¹' {t}) ≤ n := by
  choose K U hU hK using hf
  obtain ⟨c,hcount,hcover⟩ := countable_cover_nhds hU
  have := hcount.to_subtype
  obtain ⟨s,-,hs,hs0⟩ := exists_seq_strictAnti_tendsto (n : ℝ≥0)
  have hlocal (x : c) (m : ℕ) : ∀ᵐ t : ℝ, dimH (U x ∩ f ⁻¹' {t}) ≤ s m := by
    apply slice_upper (hK x) (s m) (zero_le.trans_lt (hs m))
    rw [Real.hausdorffMeasure_of_finrank_lt, Measure.coe_zero, Pi.zero_apply]
    rw [finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
    have hm : (n : ℝ) < (s m : ℝ) := by exact_mod_cast hs m
    linarith
  filter_upwards [ae_all_iff.mpr fun x ↦ ae_all_iff.mpr (hlocal x)] with t ht
  have hF : f ⁻¹' {t} = ⋃ x : c, U x ∩ f ⁻¹' {t} := by
    rw [← iUnion_inter, iUnion_subtype, hcover, univ_inter]
  have hbound (m : ℕ) : dimH (f ⁻¹' {t}) ≤ s m := by
    rw [hF, dimH_iUnion]
    exact iSup_le fun x ↦ ht x m
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.continuous_coe.tendsto _ |>.comp hs0) hbound

lemma crossing_lower {n : ℕ} {f : EuclideanSpace ℝ (Fin (n+1)) → ℝ}
    (hf : Continuous f) {a b : EuclideanSpace ℝ (Fin (n+1))} {t : ℝ} (ha : f a < t) (hb : t < f b) :
    (n : ℝ≥0∞) ≤ dimH (f ⁻¹' {t}) := by
  let v := b - a
  let H := (ℝ ∙ v)ᗮ
  let P (x : EuclideanSpace ℝ (Fin (n+1))) := H.orthogonalProjectionOnto (x-a)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h ↦ (ha.trans hb).ne (congrArg f h.symm))
  have hzero : H.orthogonalProjectionOnto v = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim : finrank ℝ H = n := Submodule.finrank_orthogonal_span_singleton hv
  have hi : Isometry (fun x : EuclideanSpace ℝ (Fin (n+1)) ↦ x-a) :=
    Isometry.of_dist_eq (fun x y ↦ dist_vsub_cancel_right x y a)
  have hLip : LipschitzWith 1 P := by
    simpa only [P, Function.comp_def, mul_one] using H.lipschitzWith_orthogonalProjectionOnto.comp hi.lipschitz
  have hnear : P '' (f ⁻¹' {t}) ∈ 𝓝 (0 : H) := by
    have h1 : ∀ᶠ z : H in 𝓝 0, f (a + z.val) < t :=
      (hf.comp (continuous_const.add continuous_subtype_val)).continuousAt.eventually_lt_const
        (by simpa using ha)
    have h2 : ∀ᶠ z : H in 𝓝 0, t < f (b + z.val) :=
      (hf.comp (continuous_const.add continuous_subtype_val)).continuousAt.eventually_const_lt
        (by simpa using hb)
    filter_upwards [h1,h2] with z hza hzb
    let g (r : ℝ) := f ((a + z.val) + r • v)
    have hg : Continuous g := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have ht : t ∈ Icc (g 0) (g 1) := by
      have he : a + z.val + v = b + z.val := by dsimp only [v]; abel
      simpa [g,he] using And.intro hza.le hzb.le
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg.continuousOn ht
    refine ⟨(a+z.val) + r • v, hr, ?_⟩
    change H.orthogonalProjectionOnto (((a+z.val)+r • v)-a) = z
    rw [show ((a+z.val)+r • v)-a = z.val+r • v by abel, map_add, map_smul, hzero]
    simp
  calc
    (n : ℝ≥0∞) = dimH (P '' (f ⁻¹' {t})) := by rw [Real.dimH_of_mem_nhds hnear, hdim]
    _ ≤ _ := hLip.dimH_image_le _

end LevelSets

open LevelSets in
theorem OMA.solution : type_of% @OMA.S_mo_355355.main := by
  intro n f hf
  let lo := {t | IsLeast (range f) t}
  let hi := {t | IsGreatest (range f) t}
  have hlo : lo.Subsingleton := fun _ ha _ hb ↦ ha.unique hb
  have hhi : hi.Subsingleton := fun _ ha _ hb ↦ ha.unique hb
  filter_upwards [all_upper hf, measure_eq_zero_iff_ae_notMem.mp (hlo.measure_zero volume),
    measure_eq_zero_iff_ae_notMem.mp (hhi.measure_zero volume)] with t htop hlow hhigh
  rcases (f ⁻¹' {t}).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact Or.inl h
  · right
    have hxt : f x = t := hx
    have ha : ∃ a, f a < t := by
      by_contra! H
      exact hlow ⟨⟨x,hxt⟩, fun _ ⟨a,ha⟩ ↦ ha ▸ H a⟩
    have hb : ∃ b, t < f b := by
      by_contra! H
      exact hhigh ⟨⟨x,hxt⟩, fun _ ⟨b,hb⟩ ↦ hb ▸ H b⟩
    exact htop.antisymm (crossing_lower hf.continuous ha.choose_spec hb.choose_spec)
