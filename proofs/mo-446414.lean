import OMAStatements.S_mo_446414

open Set MeasureTheory Filter Topology

namespace SchroedingerCounterexample

abbrev Space := Fin 1 → ℝ
noncomputable abbrev H := Lp ℂ 2 (volume : Measure Space)

def box : Set Space := univ.pi (fun _ => Ioo 0 1)

lemma box_measurable : MeasurableSet box :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)

lemma box_volume : volume box = 1 := by
  simp [box, volume_pi_pi, Real.volume_Ioo]

lemma bounds {x : Space} (h : x ∈ box) : 0 < x 0 ∧ x 0 < 1 := h 0 (mem_univ _)

noncomputable def velocity (x : Space) : ℂ := (x 0 : ℂ) * Complex.I
noncomputable def phase (t : ℝ) (x : Space) : ℂ := Complex.exp ((t : ℂ) * velocity x)

lemma phase_norm (t : ℝ) (x : Space) : ‖phase t x‖ = 1 := by
  simp [phase, velocity, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma restricted_mem {f : Space → ℂ} (hf : Continuous f) (h : ∀ x ∈ box, ‖f x‖ ≤ 1) :
    MemLp (box.indicator f) 2 volume := by
  let g := box.indicator (fun _ => (1 : ℂ))
  have hg : MemLp g 2 volume :=
    memLp_indicator_const 2 box_measurable 1 (Or.inr (by simp [box_volume]))
  refine hg.of_le (hf.aestronglyMeasurable.indicator box_measurable) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ box <;> simp [g, hx, h]

lemma mem_phase (t : ℝ) : MemLp (box.indicator (phase t)) 2 volume := by
  apply restricted_mem (by unfold phase velocity; fun_prop)
  simp [phase_norm]

lemma mem_velocity : MemLp (box.indicator velocity) 2 volume := by
  apply restricted_mem (by unfold velocity; fun_prop)
  intro x hx
  simpa [velocity, abs_of_pos (bounds hx).1] using (bounds hx).2.le

noncomputable def orbit (t : ℝ) : H := (mem_phase t).toLp _
noncomputable def tangent : H := mem_velocity.toLp _

lemma orbit_ae (t : ℝ) : ⇑(orbit t) =ᵐ[volume] box.indicator (phase t) :=
  (mem_phase t).coeFn_toLp

lemma tangent_ae : ⇑tangent =ᵐ[volume] box.indicator velocity := mem_velocity.coeFn_toLp

lemma remainder (t : ℝ) (ht : ‖t‖ ≤ 1) :
    ‖orbit t - orbit 0 - t • tangent‖ ≤ ‖t‖^2 * ‖orbit 0‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (orbit t - orbit 0) (t • tangent),
    Lp.coeFn_sub (orbit t) (orbit 0), Lp.coeFn_smul t tangent,
    orbit_ae t, orbit_ae 0, tangent_ae] with x h1 h2 h3 h4 h5 h6
  simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2 h3
  rw [h1,h2,h3,h4,h5,h6]
  by_cases hx : x ∈ box
  · have hz : ‖velocity x‖ ≤ 1 := by
      simpa [velocity, abs_of_pos (bounds hx).1] using (bounds hx).2.le
    have htz : ‖(t : ℂ) * velocity x‖ ≤ ‖t‖ := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    have herr := Complex.norm_exp_sub_one_sub_id_le (htz.trans ht)
    simpa [hx, phase, Complex.real_smul] using
      herr.trans (pow_le_pow_left₀ (norm_nonneg _) htz 2)
  · simp [hx]

lemma orbit_deriv : HasDerivAt orbit tangent 0 := by
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (g := fun t : ℝ => ‖t‖ * ‖orbit 0‖)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    calc
      _ ≤ ‖t‖⁻¹ * (‖t‖ ^ 2 * ‖orbit 0‖) :=
        mul_le_mul_of_nonneg_left (remainder t ht'.le) (by positivity)
      _ = _ := by
        by_cases hz : t = 0
        · simp [hz]
        · field_simp
  · simpa using ((continuous_norm.tendsto (0 : ℝ)).mul_const ‖orbit 0‖)

end SchroedingerCounterexample

open SchroedingerCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446414.main) := by
  intro h
  have hv := h 1 0 1 (orbit 0) orbit tangent (by
    intro t
    filter_upwards [orbit_ae t, orbit_ae 0] with x ht hz
    rw [ht, hz]
    by_cases hx : x ∈ box <;> simp [hx, phase, velocity, mul_comm, mul_left_comm, mul_assoc]) orbit_deriv
  have hbad : ∀ᵐ x : Space ∂volume, x ∉ box := by
    filter_upwards [hv, tangent_ae, orbit_ae 0] with x he hv' hz hx
    rw [hv', hz] at he
    have hi := congrArg Complex.im he
    simp [hx, phase, velocity, Complex.mul_im] at hi
    linarith [(bounds hx).1]
  have := (ae_iff.mp hbad)
  simp [box_volume] at this
