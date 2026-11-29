import OMAStatements.S_mo_459942
open Real Set Filter
theorem OMA.disproof : ¬(type_of% @OMA.S_mo_459942.main) := by
  rintro ⟨u,hu,hs,C,hC,hb⟩
  have du : Differentiable ℝ u := hu.differentiable (by norm_num)
  have du' : Differentiable ℝ (deriv u) := ((contDiff_succ_iff_deriv (n:=1)).mp hu).2.2.differentiable (by norm_num)
  let v (t : ℝ) := cosh t * u (sinh t)
  let w (t : ℝ) := sinh t * u (sinh t) + cosh t ^ 2 * deriv u (sinh t)
  let z (t : ℝ) := cosh t * ((1 + sinh t ^ 2) * deriv (deriv u) (sinh t) +
    3*sinh t * deriv u (sinh t) + u (sinh t))
  have hv (t : ℝ) : HasDerivAt v (w t) t := by
    have h := (hasDerivAt_cosh t).mul (((du _).hasDerivAt).comp t (hasDerivAt_sinh t))
    convert! h using 1 <;> dsimp [w] <;> ring
  have hw (t : ℝ) : HasDerivAt w (z t) t := by
    have h := ((hasDerivAt_sinh t).mul (((du _).hasDerivAt).comp t (hasDerivAt_sinh t))).add
      (((hasDerivAt_cosh t).pow 2).mul (((du' _).hasDerivAt).comp t (hasDerivAt_sinh t)))
    convert! h using 1 <;> dsimp [z]
    rw [Real.cosh_sq' (x:=t)]
    ring
  have hconc : ConcaveOn ℝ univ v := concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
    ((continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).continuousOn)
    (fun t _ => (hv t).hasDerivWithinAt) (fun t _ => (hw t).hasDerivWithinAt)
    (fun t _ => mul_nonpos_of_nonneg_of_nonpos (cosh_pos t).le (hs _))
  have hvpos (t : ℝ) : 0 < v t := by
    have h := (hb (sinh t)).2
    have hi : 0 < 1 / (sinh t ^ 2 + 1) := by positivity
    exact mul_pos (cosh_pos t) (pos_of_mul_pos_right (hi.trans_le h) hC.le)
  have hub (t : ℝ) : v t * cosh t ≤ C := by
    have h := (hb (sinh t)).1
    rw [← cosh_sq,one_div,← div_eq_inv_mul] at h
    have hh := (div_le_div_iff₀ hC (sq_pos_of_pos (cosh_pos t))).mp h
    dsimp [v]
    nlinarith only [hh]
  have h₀ := hvpos 0
  let T := log (4*C/v 0+2)
  have hT : 2*C/v 0 < cosh T := by
    rw [cosh_eq,show exp T = 4*C/v 0+2 from exp_log (by positivity)]
    rw [show 4*C/v 0 = 2 * (2*C/v 0) by ring]
    linarith [exp_pos (-T)]
  have hmid := hconc.2 (mem_univ (0:ℝ)) (mem_univ (2*T))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,one_div] at hmid
  rw [show (2:ℝ)⁻¹ * (2*T) = T by ring] at hmid
  have hlt : 2*C < cosh T * v 0 := (div_lt_iff₀ h₀).mp hT
  have hm : v 0 ≤ 2*v T := by linarith [hvpos (2*T)]
  nlinarith [mul_le_mul_of_nonneg_left hm (cosh_pos T).le,hub T]
