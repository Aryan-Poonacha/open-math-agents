import OMAStatements.S_mo_337288

open scoped ContDiff
open OMA.S_mo_337288

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  let j : Fin n := ⟨0,hn⟩
  let e := EuclideanSpace.single j (1:ℂ)
  have hfc (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ Metric.ball 0 1) :
      ContDiffAt ℝ 1 f z := (hf z hz).contDiffAt.restrict_scalars ℝ
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1/2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcont : ContinuousOn (fun z => fderiv ℝ f z e) (Metric.closedBall 0 (1/2)) := by
    intro z hz
    exact (((hfc _ (hsub hz)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  let K := (M+ε+1)/δ
  have hK : 0 < K := div_pos (by linarith) hδ
  let P : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.reCLM.comp (PiLp.proj 2 (fun _ : Fin n => ℂ) j)
  have he : P e = 1 := by simp [P,e,PiLp.proj_apply]
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    ((K:ℂ)*Complex.I) • Complex.ofRealCLM.comp P
  let g := fun z => (δ:ℂ)*Complex.exp (L z)
  have hnorm (z : EuclideanSpace ℂ (Fin n)) : ‖Complex.exp (L z)‖ = 1 := by
    simp [L,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  refine ⟨g,?_,?_,?_⟩
  · apply ContDiff.contDiffOn
    exact contDiff_const.mul (Complex.contDiff_exp.comp L.contDiff)
  · intro z _; simp [g,norm_mul,hnorm,Real.norm_eq_abs,abs_of_pos hδ]
  · intro z hz _
    have hfz := (hfc z (hsub (Metric.ball_subset_closedBall hz))).differentiableAt one_ne_zero
    let D : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
      (δ:ℂ) • ((Complex.exp (L z) • (1 : ℂ →L[ℝ] ℂ)).comp L)
    have hd : HasFDerivAt g D z :=
      (((Complex.hasStrictFDerivAt_exp_real (L z)).hasFDerivAt.comp z L.hasFDerivAt).const_smul (δ:ℂ))
    have hde : ‖D e‖ = M+ε+1 := by
      simp [D,L,he,ContinuousLinearMap.smul_apply,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hδ,abs_of_pos hK,norm_mul,hnorm]
      dsimp [K]; field_simp; exact hnorm z
    let d := fderiv ℝ (fun w => f w + g w) z
    have hd' : d e = fderiv ℝ f z e + D e := by
      exact congrArg (fun A : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ => A e) (hfz.hasFDerivAt.add hd).fderiv
    have hlo : ε < ‖d e‖ := by
      have hrev := norm_le_add_norm_add (D e) (fderiv ℝ f z e)
      rw [add_comm (D e),← hd',hde] at hrev
      linarith [hM z (Metric.ball_subset_closedBall hz)]
    apply lt_of_lt_of_le hlo
    apply Real.le_sqrt_of_sq_le
    let T (k : Fin n) := ‖d (EuclideanSpace.single k (1:ℂ))‖^2 +
      ‖d (Complex.I • EuclideanSpace.single k (1:ℂ))‖^2
    change ‖d e‖^2 ≤ ∑ k, T k
    calc _ ≤ T j := by exact le_add_of_nonneg_right (sq_nonneg _)
         _ ≤ _ := Finset.single_le_sum (fun k _ => by dsimp [T]; positivity) (Finset.mem_univ j)
