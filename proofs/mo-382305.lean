import OMAStatements.S_mo_382305

/-
Write X = 1/g and q(s) = 1 − s − s²h(s). Then X′ = q(1/X).
Integrating the reciprocal speed gives an increasing time coordinate T.
The difference between T(X) and X + log X is a bounded function of 1/X.
-/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace SmallDataODE

private def q (h : ℝ → ℝ) (s : ℝ) := 1 - s - s^2 * h s

private lemma interval_data {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) :
    ∃ d > 0, ∀ s ∈ Icc 0 d, ContinuousAt h s ∧ 1/2 < q h s ∧ q h s < 2 := by
  have hc : ContinuousAt (q h) 0 :=
    (continuousAt_const.sub continuousAt_id).sub ((continuousAt_id.pow 2).mul hh.continuousAt)
  have ev := hh.eventually_continuousAt.and
    ((hc.eventually (Ioo_mem_nhds (a := 1/2) (b := 2) (by norm_num [q]) (by norm_num [q]))))
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨d/2, by positivity, fun s hs => hd' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  linarith [hs.2]

private lemma make_clock (p : ℝ → ℝ) (hc : Continuous p)
    (hp : ∀ x, 1 / 2 < p x ∧ p x < 2) (a : ℝ) :
    ∃ T : ℝ ≃o ℝ, T a = 0 ∧ ∀ x, HasDerivAt T (p x)⁻¹ x := by
  let F := fun u => ∫ x in a..u, (p x)⁻¹
  have hp0 (x) : 0 < p x := by linarith [(hp x).1]
  have hD (x) : HasDerivAt F (p x)⁻¹ x :=
    ((hc.inv₀ fun z => (hp0 z).ne').integral_hasStrictDerivAt a x).hasDerivAt
  have hdiff : Differentiable ℝ F := fun x => (hD x).differentiableAt
  have lower {u v : ℝ} (huv : u ≤ v) : 1/2 * (v-u) ≤ F v - F u := by
    apply mul_sub_le_image_sub_of_le_deriv hdiff _ huv
    intro x
    rw [(hD x).deriv, ← one_div]
    exact one_div_le_one_div_of_le (hp0 x) (hp x).2.le
  have mono : StrictMono F := fun u v huv => by linarith [lower huv.le]
  have h0 : F a = 0 := by simp [F]
  have onto : Function.Surjective F := by
    intro y
    let b := 2 * |y| + 1
    have hb : 0 ≤ b := by dsimp [b]; positivity
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc (show a-b ≤ a+b by linarith)
      hdiff.continuous.continuousOn (show y ∈ Icc (F (a-b)) (F (a+b)) by
        have h₁ := lower (show a-b ≤ a by linarith)
        have h₂ := lower (show a ≤ a+b by linarith)
        dsimp [b] at h₁ h₂
        constructor <;> linarith [le_abs_self y, neg_abs_le y])
    exact ⟨z, hz⟩
  exact ⟨mono.orderIsoOfSurjective F onto, h0, hD⟩

private lemma inverse_bounds (T : ℝ ≃o ℝ) {p : ℝ → ℝ} {a : ℝ} (h0 : T a = 0)
    (hp : ∀ x, 1 / 2 < p x ∧ p x < 2) (hT : ∀ x, HasDerivAt T (p x)⁻¹ x) :
    (∀ t, HasDerivAt T.symm (p (T.symm t)) t) ∧
    ∀ t : ℝ, 0 ≤ t → a + t/2 ≤ T.symm t ∧ T.symm t ≤ a + 2*t := by
  have hX (t) : HasDerivAt T.symm (p (T.symm t)) t := by
    have pos : 0 < p (T.symm t) := by linarith [(hp (T.symm t)).1]
    simpa only [inv_inv] using HasDerivAt.of_local_left_inverse
      (T.symm.continuous.continuousAt (x := t)) (hT (T.symm t))
      (inv_ne_zero pos.ne') (Eventually.of_forall T.apply_symm_apply)
  refine ⟨hX, ?_⟩
  intro t ht
  have hdiff : Differentiable ℝ T.symm := fun x => (hX x).differentiableAt
  have low := mul_sub_le_image_sub_of_le_deriv hdiff
    (fun x => ((hX x).deriv.symm ▸ (hp (T.symm x)).1.le)) ht
  have high := image_sub_le_mul_sub_of_deriv_le hdiff
    (fun x => ((hX x).deriv.symm ▸ (hp (T.symm x)).2.le)) ht
  have hX0 : T.symm 0 = a := by rw [← h0, T.symm_apply_apply]
  constructor <;> linarith

-- Along any solution in the small interval the time coordinate has derivative one.
-- Continuous induction extends equality from the initial point to the entire half-line.
private lemma clock_unique {h u g : ℝ → ℝ} {d : ℝ} (T : ℝ ≃o ℝ)
    (hT : ∀ s ∈ Ioo 0 d, HasDerivAt T (q h s)⁻¹ s⁻¹)
    (hq : ∀ s ∈ Ioo 0 d, q h s ≠ 0)
    (hg : ContinuousOn g (Ici 0)) (hgr : ∀ t ≥ 0, g t ∈ Ioo 0 d)
    (hgt : ∀ t ≥ 0, T (g t)⁻¹ = t) (h0 : u 0 = g 0)
    (hu : ∀ t ≥ 0, HasDerivWithinAt u (-(u t)^2 * q h (u t)) (Ici 0) t) :
    EqOn u g (Ici 0) := by
  have huc : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt
  intro b hb
  let E := {t | u t = g t}
  have closed : IsClosed (E ∩ Icc 0 b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (huc.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self)
  apply closed.Icc_subset_of_forall_mem_nhdsWithin (show 0 ∈ E from h0) _ (right_mem_Icc.mpr hb)
  rintro x ⟨he, hx, -⟩
  have heq : u x = g x := he
  have hux : u x ∈ Ioo 0 d := heq ▸ hgr x hx
  have near : u ⁻¹' Ioo 0 d ∈ 𝓝[≥] x :=
    ((huc x hx).mono (Ici_subset_Ici.mpr hx)).preimage_mem_nhdsWithin (Ioo_mem_nhds hux.1 hux.2)
  obtain ⟨z, hxz, hz⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp near
  have dclock (t) (ht : t ∈ Icc x z) :
      HasDerivWithinAt (fun v => T (u v)⁻¹) 1 (Ici t) t := by
    have hr : u t ∈ Ioo 0 d := hz ht
    have ht0 := hx.trans ht.1
    have chain := (hT _ hr).comp_hasDerivWithinAt t
      (((hu t ht0).mono (Ici_subset_Ici.mpr ht0)).inv hr.1.ne')
    apply chain.congr_deriv
    field_simp [hr.1.ne', hq _ hr]
  have same : EqOn (fun t => T (u t)⁻¹) id (Icc x z) := by
    apply eq_of_has_deriv_right_eq (fun t ht => dclock t (mem_Icc_of_Ico ht))
      (fun t _ => (hasDerivAt_id t).hasDerivWithinAt)
    · exact T.continuous.continuousOn.comp
        ((huc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))).inv₀
          (fun t ht => (hz ht).1.ne')) (mapsTo_univ _ _)
    · exact continuous_id.continuousOn
    · simpa [heq] using hgt x hx
  apply mem_of_superset (Icc_mem_nhdsGT hxz)
  intro t ht
  change u t = g t
  apply inv_injective (G := ℝ)
  exact T.injective ((same ht).trans (hgt t (hx.trans ht.1)).symm)

private noncomputable def remainder (h : ℝ → ℝ) (s : ℝ) := (1 + (1+s) * h s) / q h s

private lemma make_primitive {d : ℝ} (hd : 0 < d) (h : ℝ → ℝ)
    (hc : ∀ s ∈ Icc 0 d, ContinuousAt h s ∧ q h s ≠ 0) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ s ∈ Icc 0 d, HasDerivAt F (remainder h s) s := by
  let c (x : ℝ) := max 0 (min x d)
  have hmem (x) : c x ∈ Icc 0 d := ⟨le_max_left .., max_le hd.le (min_le_right ..)⟩
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hr (s) (hs : s ∈ Icc 0 d) : ContinuousAt (remainder h) s := by
    have h₁ := (hc s hs).1
    have h₂ := (hc s hs).2
    unfold remainder
    apply ContinuousAt.div _ _ h₂
    · fun_prop
    · unfold q
      fun_prop
  have hR : Continuous (fun x => remainder h (c x)) :=
    continuous_iff_continuousAt.mpr fun x => (hr _ (hmem x)).comp hcc.continuousAt
  let F (x : ℝ) := ∫ v in 0..x, remainder h (c v)
  have hF (s) : HasDerivAt F (remainder h (c s)) s := (hR.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨F, continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt), ?_⟩
  intro s hs
  simpa [c, min_eq_left hs.2, max_eq_right hs.1] using hF s

-- Differentiating the correction uses the identity 1/q(s) = 1+s+s²·remainder(s).
private lemma expansion {h F : ℝ → ℝ} {a d : ℝ} (T : ℝ ≃o ℝ)
    (ha : 0 < a) (had : a⁻¹ ≤ d) (h0 : T a = 0)
    (hF : ∀ s ∈ Icc 0 d, HasDerivAt F (remainder h s) s)
    (hT : ∀ x ≥ a, HasDerivAt T (q h x⁻¹)⁻¹ x)
    (hq : ∀ s ∈ Icc 0 d, q h s ≠ 0) {x : ℝ} (hx : a ≤ x) :
    T x = (x-a) + (Real.log x - Real.log a) + (F a⁻¹ - F x⁻¹) := by
  let J (z : ℝ) := (z-a) + (Real.log z - Real.log a) + (F a⁻¹ - F z⁻¹)
  have hJ (z) (hz : a ≤ z) : HasDerivAt J (q h z⁻¹)⁻¹ z := by
    have hz0 := ha.trans_le hz
    have hzi : z⁻¹ ∈ Icc 0 d :=
      ⟨(inv_pos.mpr hz0).le, ((inv_le_inv₀ hz0 ha).mpr hz).trans had⟩
    have hj := (((hasDerivAt_id z).sub_const a).add
      ((Real.hasDerivAt_log hz0.ne').sub_const (Real.log a))).add
      (((hF z⁻¹ hzi).comp z (hasDerivAt_inv hz0.ne')).const_sub (F a⁻¹))
    apply hj.congr_deriv
    unfold remainder
    field_simp [hq _ hzi, hz0.ne']
    unfold q
    field_simp
    <;> ring
  exact eq_of_has_deriv_right_eq (fun t ht => (hT t ht.1).hasDerivWithinAt)
    (fun t ht => (hJ t ht.1).hasDerivWithinAt) T.continuous.continuousOn
    (fun t ht => (hJ t ht.1).continuousAt.continuousWithinAt) (by simp [J, h0])
    x (right_mem_Icc.mpr hx)

private lemma bound_y {a α t X Z C : ℝ}
    (ha : 0 < a) (hα : α = a⁻¹) (ht : 0 ≤ t)
    (hlo : a + t/2 ≤ X) (hhi : X ≤ a + 2*t)
    (hZ : |Z| ≤ C)
    (eq : t = (X-a) + (Real.log X - Real.log a) + Z) :
    |a+t-X-Real.log (1+α*t)| ≤ C + Real.log 2 := by
  have hx : 0 < X := by linarith
  have hat : 0 < a+t := by positivity
  have hid : 1 + α*t = (a+t)/a := by rw [hα]; field_simp
  have hre : a+t-X-Real.log (1+α*t) = Z + Real.log (X/(a+t)) := by
    rw [hid, Real.log_div hat.ne' ha.ne', Real.log_div hx.ne' hat.ne']
    linarith
  have lo : (2 : ℝ)⁻¹ ≤ X/(a+t) := (le_div_iff₀ hat).mpr (by linarith)
  have hi : X/(a+t) ≤ 2 := (div_le_iff₀ hat).mpr (by linarith)
  have loglo := Real.log_le_log (by norm_num : 0 < (2 : ℝ)⁻¹) lo
  rw [Real.log_inv] at loglo
  rw [hre]
  exact (abs_add_le _ _).trans (add_le_add hZ (abs_le.mpr
    ⟨loglo, Real.log_le_log (div_pos hx hat) hi⟩))

end SmallDataODE

open SmallDataODE in
theorem OMA.solution : type_of% @OMA.S_mo_382305.main := by
  intro h hh
  obtain ⟨d, hd, data⟩ := interval_data hh
  have qpos (s) (hs : s ∈ Icc 0 d) : 0 < q h s := by linarith [(data s hs).2.1]
  let clip (x : ℝ) := (max d⁻¹ x)⁻¹
  have hmax (x : ℝ) : 0 < max d⁻¹ x := (inv_pos.mpr hd).trans_le (le_max_left ..)
  have hclip (x) : clip x ∈ Icc 0 d :=
    ⟨(inv_pos.mpr (hmax x)).le, (inv_le_comm₀ (hmax x) hd).mpr (le_max_left ..)⟩
  have hc : Continuous clip := (continuous_const.max continuous_id).inv₀ fun x => (hmax x).ne'
  let p (x : ℝ) := q h (clip x)
  have pc : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hhx := (data (clip x) (hclip x)).1.comp (hc.continuousAt (x := x))
    exact (continuousAt_const.sub hc.continuousAt).sub ((hc.continuousAt.pow 2).mul hhx)
  have pb (x) : 1/2 < p x ∧ p x < 2 := (data (clip x) (hclip x)).2
  have pval (x) (hx : d⁻¹ ≤ x) : p x = q h x⁻¹ := by simp [p, clip, max_eq_right hx]
  obtain ⟨F, hFc, hF⟩ := make_primitive hd h (fun s hs => ⟨(data s hs).1, (qpos s hs).ne'⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFc.continuousOn : ContinuousOn F (Icc 0 d))
  refine ⟨d, hd, ?_⟩
  intro α hα hαd
  let a := α⁻¹
  have ha : 0 < a := inv_pos.mpr hα
  have hai : a⁻¹ = α := inv_inv _
  have hda : d⁻¹ ≤ a := (inv_le_inv₀ hd hα).mpr hαd.le
  obtain ⟨T, hTa, hT⟩ := make_clock p pc pb a
  obtain ⟨hX, hbounds⟩ := inverse_bounds T hTa pb hT
  have hX0 : T.symm 0 = a := by rw [← hTa, T.symm_apply_apply]
  have haX (t) (ht : 0 ≤ t) : a ≤ T.symm t := by linarith [(hbounds t ht).1]
  have hXp (t) (ht : 0 ≤ t) := ha.trans_le (haX t ht)
  let g (t : ℝ) := (T.symm t)⁻¹
  have hg0 : g 0 = α := by simp [g, hX0, hai]
  have hgr (t) (ht : 0 ≤ t) : g t ∈ Ioo 0 d := by
    refine ⟨inv_pos.mpr (hXp t ht), lt_of_le_of_lt ?_ hαd⟩
    rw [← hai]
    exact (inv_le_inv₀ (hXp t ht) ha).mpr (haX t ht)
  have hgD (t) (ht : 0 ≤ t) :
      HasDerivAt g (-(g t)^2 + (g t)^3 + (g t)^4 * h (g t)) t := by
    apply ((hX t).inv (hXp t ht).ne').congr_deriv
    rw [pval _ (hda.trans (haX t ht))]
    dsimp [g,q]
    field_simp [(hXp t ht).ne']
    <;> ring
  let y (t : ℝ) := a+t-T.symm t-Real.log (1+α*t)
  refine ⟨g, y, ⟨hg0, fun t ht => (hgD t ht).hasDerivWithinAt⟩, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨hu0, hu⟩
    refine clock_unique T (h := h) (d := d) ?_ ?_ ?_ hgr ?_ (hu0.trans hg0.symm) ?_
    · intro s hs
      have hds := (inv_le_inv₀ hd hs.1).mpr hs.2.le
      simpa only [pval _ hds, inv_inv] using hT s⁻¹
    · exact fun s hs => (qpos s (Ioo_subset_Icc_self hs)).ne'
    · exact fun t ht => (hgD t ht).continuousAt.continuousWithinAt
    · intro t _
      simp [g]
    · intro t ht
      apply (hu t ht).congr_deriv
      unfold q
      ring
  · simp [y, hX0]
  · refine ⟨2*C + Real.log 2, ?_⟩
    intro t ht
    have hexp := expansion T ha (hai ▸ hαd.le) hTa hF
      (fun x hx => pval x (hda.trans hx) ▸ hT x) (fun s hs => (qpos s hs).ne') (haX t ht)
    rw [T.apply_symm_apply, hai] at hexp
    apply bound_y ha hai.symm ht (hbounds t ht).1 (hbounds t ht).2 _ hexp
    have h₁ := hC α ⟨hα.le,hαd.le⟩
    have h₂ := hC (g t) (Ioo_subset_Icc_self (hgr t ht))
    calc
      |F α - F (T.symm t)⁻¹| ≤ |F α| + |F (g t)| := abs_sub _ _
      _ ≤ 2*C := by simpa [two_mul] using add_le_add h₁ h₂
  · intro t ht
    refine ⟨(hgr t ht).1.ne', ?_⟩
    dsimp [y,g,a]
    field_simp [hα.ne', (hXp t ht).ne']
    <;> ring
