import OMAStatements.S_mo_409445

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform

namespace HilbertKernel

abbrev E := OMA.S_mo_409445.Space 1

noncomputable def bump : ContDiffBump (0 : E) := default

noncomputable def kernel (a : ℝ) (z : E × E) : ℂ :=
  (bump z.1 : ℂ) * (Real.fourierChar (-inner ℝ z.2 (a • z.1)) : ℂ) * (bump z.2 : ℂ)

theorem kernel_norm (a : ℝ) (z : E × E) :
    ‖kernel a z‖ = bump z.1 * bump z.2 := by
  simp only [kernel, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg bump.nonneg]

theorem kernel_mem (a : ℝ) : MemLp (kernel a) 2 volume := by
  have h : MemLp (fun x : E => bump x) 2 volume :=
    bump.continuous.memLp_of_hasCompactSupport bump.hasCompactSupport
  have hc : Continuous (kernel a) := by
    unfold kernel
    have h₁ := bump.continuous.comp (continuous_fst (X := E) (Y := E))
    have h₂ := bump.continuous.comp (continuous_snd (X := E) (Y := E))
    exact ((Complex.continuous_ofReal.comp h₁).mul
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop)))).mul
      (Complex.continuous_ofReal.comp h₂)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  simp_rw [kernel_norm, mul_pow]
  exact h.integrable_sq.mul_prod h.integrable_sq

theorem sq_integrable (f : 𝓢(E, ℂ)) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2)

theorem bump_shrinks (x : E) (c : ℂ) : ‖(bump x : ℂ) * c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact pow_le_pow_left₀ (mul_nonneg bump.nonneg (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) bump.le_one) 2

theorem estimate (a : ℝ) (ha : 0 < a) (f : 𝓢(E, ℂ)) :
    (∫ x, ‖∫ y, kernel a (x, y) * f y‖ ^ 2) ≤ a⁻¹ * ∫ y, ‖f y‖ ^ 2 := by
  let g := SchwartzMap.smulLeftCLM ℂ (fun x : E => (bump x : ℂ)) f
  have hb : (fun x : E => (bump x : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal
      (bump.hasCompactSupport.hasTemperateGrowth bump.contDiff)
  have hg (x : E) : g x = (bump x : ℂ) * f x :=
    SchwartzMap.smulLeftCLM_apply_apply hb f x
  have htransform (x : E) :
      (∫ y, kernel a (x, y) * f y) = (bump x : ℂ) * 𝓕 g (a • x) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [kernel, Circle.smul_def, hg, smul_eq_mul]
    ring
  calc
    _ = ∫ x, ‖(bump x : ℂ) * 𝓕 g (a • x)‖ ^ 2 := by simp_rw [htransform]
    _ ≤ ∫ x, ‖𝓕 g (a • x)‖ ^ 2 := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun x => sq_nonneg _))
        (MeasureTheory.Integrable.comp_smul (sq_integrable (𝓕 g)) ha.ne')
      exact ae_of_all _ (fun x => bump_shrinks x _)
    _ = a⁻¹ * ∫ x, ‖g x‖ ^ 2 := by
      have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
        (fun x => ‖𝓕 g x‖ ^ 2) a (hR := ha.le)
      simpa only [finrank_euclideanSpace_fin, pow_one, smul_eq_mul,
        SchwartzMap.integral_norm_sq_fourier] using he
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
      apply integral_mono (sq_integrable g) (sq_integrable f)
      intro x
      change ‖g x‖ ^ 2 ≤ ‖f x‖ ^ 2
      rw [hg]
      exact bump_shrinks x _

end HilbertKernel

open HilbertKernel in
theorem OMA.solution : type_of% @OMA.S_mo_409445.main := by
  intro h
  let a (n : ℕ) : ℝ := n + 1
  let K (n : ℕ) := kernel (a n)
  have hu : ∃ C : ℝ, ∀ n, (∫ z, ‖K n z‖ ^ 2) ≤ C := by
    refine ⟨∫ z : E × E, (bump z.1 * bump z.2) ^ 2, fun n => ?_⟩
    simp only [K, kernel_norm, le_refl]
  have hop (ε : ℝ) (hp : 0 < ε) : ∀ᶠ n in atTop, ∀ f : 𝓢(E, ℂ),
      (∫ x, ‖∫ y, (K n (x, y) - 0) * f y‖ ^ 2) ≤ ε * ∫ y, ‖f y‖ ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    filter_upwards [eventually_ge_atTop N] with n hn f
    have hpos : 0 < a n := by dsimp [a]; positivity
    have han : (a n)⁻¹ ≤ ε := by
      apply (inv_le_comm₀ hpos hp).2
      have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [a]
      linarith
    simp only [sub_zero]
    exact (estimate _ hpos f).trans
      (mul_le_mul_of_nonneg_right han (integral_nonneg (fun y => sq_nonneg _)))
  obtain ⟨s, _, hs⟩ := h 1 Nat.zero_lt_one K (fun _ => 0)
    (fun n => kernel_mem _) (by simpa using (MemLp.zero : MemLp (0 : E × E → ℂ) 2 volume)) hu hop
  have heq : (fun z : E × E => bump z.1 * bump z.2) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hs] with z hz
    have hn := hz.norm
    simp only [K, kernel_norm, norm_zero] at hn
    exact tendsto_nhds_unique tendsto_const_nhds hn
  have hevery := MeasureTheory.Measure.eq_of_ae_eq heq
    ((bump.continuous.comp continuous_fst).mul (bump.continuous.comp continuous_snd)) continuous_const
  have h0 := congrFun hevery (0, 0)
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  simpa [hb] using h0
