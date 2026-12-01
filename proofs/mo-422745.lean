import OMAStatements.S_mo_422745

open Filter Topology

namespace OMA.P_mo_422745

/-- A function holomorphic on the open unit disc, with a double pole at `-1`. -/
noncomputable def H (z : ℂ) : ℂ := Complex.exp (-(1 - z)⁻¹) * ((1 + z) ^ 2)⁻¹

/-- Its Taylor coefficients at `0`. -/
noncomputable def b (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0

/-- The real coefficient sequence of the counterexample. -/
noncomputable def a (n : ℕ) : ℝ := (b n).re

/-- A globally smooth function that agrees with the sum of the series on `[0,1)`. -/
noncomputable def F : ℝ → ℝ :=
  fun x => expNegInvGlue (1 - x) / ((1 + x) ^ 2 + expNegInvGlue (-x))

theorem H_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have h1 : (1 - z) ≠ 0 := by
    intro h
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1] at hz'
    simp at hz'
  have h2 : (1 + z) ≠ 0 := by
    intro h
    have hz1 : z = -1 := by linear_combination h
    rw [hz1] at hz'
    simp at hz'
  have e1 : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) z :=
    ((differentiableAt_const _).sub differentiableAt_id).inv h1
  have e2 : DifferentiableAt ℂ (fun z : ℂ => ((1 + z) ^ 2)⁻¹) z :=
    (((differentiableAt_const _).add differentiableAt_id).pow 2).inv (pow_ne_zero 2 h2)
  exact (e1.neg.cexp.mul e2).differentiableWithinAt

theorem hasSum_b {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n => b n * z ^ n) (H z) := by
  have h := Complex.hasSum_taylorSeries_on_ball H_diff (z := z) (by simpa using hz)
  refine h.congr_fun ?_ |>.mono_left le_rfl
  intro n
  simp only [b, smul_eq_mul, sub_zero]
  ring

theorem H_ofReal (x : ℝ) :
    H (x : ℂ) = ((Real.exp (-(1 - x)⁻¹) / (1 + x) ^ 2 : ℝ) : ℂ) := by
  unfold H
  push_cast
  ring

theorem hasSum_a {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => a n * x ^ n) (Real.exp (-(1 - x)⁻¹) / (1 + x) ^ 2) := by
  have h := Complex.hasSum_re (hasSum_b (z := (x : ℂ)) (by simpa using hx))
  rw [H_ofReal, Complex.ofReal_re] at h
  convert h using 2 with n
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rfl

theorem a_unbounded : ¬ ∃ M : ℝ, ∀ n, |a n| ≤ M := by
  rintro ⟨M, hM⟩
  have key : ∀ r : ℝ, 0 ≤ r → r < 1 → Real.exp (-1) ≤ M * (1 - r) := by
    intro r hr0 hr1
    have hs := hasSum_a (x := -r) (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1)
    have hg : HasSum (fun n => M * r ^ n) (M * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left M
    have hb := hs.norm_le_of_bounded hg (fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg hr0 n))
    have h1r : 0 < 1 - r := by linarith
    have hexp : Real.exp (-1) ≤ Real.exp (-(1 - -r)⁻¹) := by
      apply Real.exp_le_exp.mpr
      have : (1 - -r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have e : (1 + -r) = 1 - r := by ring
    rw [Real.norm_eq_abs, e, abs_of_nonneg (by positivity)] at hb
    have h2 := mul_le_mul_of_nonneg_right hb (sq_nonneg (1 - r))
    have e1 : Real.exp (-(1 - -r)⁻¹) / (1 - r) ^ 2 * (1 - r) ^ 2 = Real.exp (-(1 - -r)⁻¹) := by
      field_simp
    have e2 : M * (1 - r)⁻¹ * (1 - r) ^ 2 = M * (1 - r) := by
      field_simp
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hE : 0 < Real.exp (-1) := Real.exp_pos _
  have hE1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-1) / (2 * (M + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have h := key (1 - δ) (by linarith) (by linarith)
  have h3 : δ * (2 * (M + 1)) = Real.exp (-1) := by
    rw [hδ]
    field_simp
  nlinarith

theorem bdd_of_tendsto {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    ∃ C, ∀ n, |u n| ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h)
  exact ⟨C, fun n => by simpa using hC (u n) ⟨n, rfl⟩⟩

theorem summable_abs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => |a n| * r ^ n) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + r) / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hrs : r < s := by linarith
  have hsum := (hasSum_a (x := s) (by rw [abs_of_pos hs0]; exact hs1)).summable
  obtain ⟨C, hC⟩ := bdd_of_tendsto hsum.tendsto_atTop_zero
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (div_nonneg hr0 hs0.le) ((div_lt_one hs0).mpr hrs)).mul_left C)
  have h := hC n
  rw [abs_mul, abs_pow, abs_of_pos hs0] at h
  rw [div_pow]
  calc |a n| * r ^ n = |a n| * s ^ n * (r ^ n / s ^ n) := by field_simp
    _ ≤ C * (r ^ n / s ^ n) := mul_le_mul_of_nonneg_right h (by positivity)

theorem not_summable {r : ℝ} (hr : 1 < r) : ¬ Summable (fun n => |a n| * r ^ n) := by
  intro h
  obtain ⟨C, hC⟩ := bdd_of_tendsto h.tendsto_atTop_zero
  refine a_unbounded ⟨C, fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ hr.le
  have h2 := hC n
  rw [abs_mul, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < r ^ n)] at h2
  nlinarith [abs_nonneg (a n)]

theorem no_limit :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have h2 : Tendsto a atTop (𝓝 (L - L)) := by
    refine h1.congr (fun n => ?_)
    simp [Finset.sum_range_succ]
  exact a_unbounded (bdd_of_tendsto h2)

theorem F_den_pos (x : ℝ) : 0 < (1 + x) ^ 2 + expNegInvGlue (-x) := by
  rcases le_or_gt 0 x with h | h
  · have h1 : 0 < (1 + x) ^ 2 := by positivity
    linarith [expNegInvGlue.nonneg (-x)]
  · have h1 := expNegInvGlue.pos_of_pos (show 0 < -x by linarith)
    positivity

theorem F_contDiff (k : ℕ) : ContDiff ℝ k F := by
  refine ContDiff.div ?_ ?_ (fun x => (F_den_pos x).ne')
  · exact expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  · exact ((contDiff_const.add contDiff_id).pow 2).add (expNegInvGlue.contDiff.comp contDiff_neg)

theorem F_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    F x = Real.exp (-(1 - x)⁻¹) / (1 + x) ^ 2 := by
  simp only [F]
  rw [expNegInvGlue.zero_of_nonpos (by linarith : -x ≤ 0), add_zero]
  congr 1
  simp [expNegInvGlue, not_le.mpr (by linarith : 0 < 1 - x)]

theorem F_flat (k : ℕ) : iteratedDerivWithin k F (Set.Icc 0 1) 1 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (F_contDiff k).contDiffAt (Set.right_mem_Icc.mpr zero_le_one)]
  have hc : Continuous (iteratedDeriv k F) := (F_contDiff k).continuous_iteratedDeriv' k
  have hz : Set.Ioi (1 : ℝ) ⊆ {x | iteratedDeriv k F x = 0} := by
    intro x hx
    have h0 : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [F]
      rw [expNegInvGlue.zero_of_nonpos (by linarith [Set.mem_Ioi.mp hy]), zero_div]
    show iteratedDeriv k F x = 0
    rw [h0.iteratedDeriv_eq k]
    simp
  have hcl : IsClosed {x | iteratedDeriv k F x = 0} := isClosed_eq hc continuous_const
  have h := hcl.closure_subset_iff.mpr hz
  rw [closure_Ioi] at h
  exact h (Set.mem_Ici.mpr le_rfl)

end OMA.P_mo_422745

open OMA.P_mo_422745 in
theorem OMA.solution : type_of% @OMA.S_mo_422745.main := by
  intro h
  exact no_limit (h a F (fun r hr0 hr1 => summable_abs hr0 hr1) (fun r hr => not_summable hr)
    (fun x hx => by
      rw [F_eq hx.1 hx.2]
      exact hasSum_a (by rw [abs_of_nonneg hx.1]; exact hx.2))
    (fun k => (F_contDiff k).contDiffOn) F_flat)
