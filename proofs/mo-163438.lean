import OMAStatements.S_mo_163438

open MeasureTheory Set
open scoped FourierTransform

namespace IntervalIndicator

noncomputable def f : ℝ → ℂ := (Icc 0 1).indicator (fun _ => 1)

theorem in_Lp (p : ENNReal) : MemLp f p volume :=
  memLp_indicator_const p measurableSet_Icc 1 (Or.inr (by simp [Real.volume_Icc]))

-- A continuous representative must agree with each constant all the way to the boundary.
theorem boundary {F : ℝ → ℂ} (hF : Continuous F) (he : f =ᵐ[volume] F)
    {a b : ℝ} (hab : a ≠ b) {c : ℂ} (h : ∀ x ∈ Ioo a b, f x = c) :
    EqOn F (fun _ => c) (Icc a b) := by
  have ha : F =ᵐ[volume.restrict (Ioo a b)] (fun _ => c) := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [he] with x hx
    exact fun hmem => hx.symm.trans (h x hmem)
  rw [← closure_Ioo hab]
  exact (Measure.eqOn_open_of_ae_eq ha isOpen_Ioo hF.continuousOn
    continuousOn_const).closure hF continuous_const

theorem jump {F : ℝ → ℂ} (hF : Continuous F) (he : f =ᵐ[volume] F) : False := by
  have left := boundary hF he (a := -1) (b := 0) (c := 0) (by norm_num) (by
    intro x hx
    exact indicator_of_notMem (fun hp => (not_lt_of_ge hp.1) hx.2) _)
  have right := boundary hF he (a := 0) (b := 1) (c := 1) (by norm_num) (by
    intro x hx
    exact indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2.le⟩) _)
  have h0 : F 0 = 0 := left (by norm_num)
  have h1 : F 0 = 1 := right (by norm_num)
  exact zero_ne_one (h0.symm.trans h1)

end IntervalIndicator

open IntervalIndicator in
theorem OMA.solution : type_of% @OMA.S_mo_163438.main := by
  intro h
  have hf : Integrable f := memLp_one_iff_integrable.mp (in_Lp 1)
  have hg : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hbounded : MemLp (𝓕 f) ⊤ volume := memLp_top_of_bound hg.aestronglyMeasurable
    (∫ x, ‖f x‖) (ae_of_all _ (VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) f))
  have test (φ : SchwartzMap ℝ ℂ) :
      (∫ y : ℝ, (𝓕 f) y * φ y) = ∫ x : ℝ, f x * (𝓕 φ) x := by
    simpa only [flip_innerₗ, smul_eq_mul] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hf (φ.integrable (μ := volume)))
  obtain ⟨m, _, he⟩ := h ⊤ (by simp) f (𝓕 f) (in_Lp _) (in_Lp _) hbounded hbounded test
  exact jump (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner (m.integrable_rnDeriv m.variation)) he
