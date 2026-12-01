import OMAStatements.S_mo_284015

open scoped BoundedContinuousFunction
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_284015.main := by
  intro G X B _ _ _ _ _ _ μ _ _ _ _ _ _ q _ _ _ _ _ S hS
  have peak (x : X) (f : B →ᵇ ℂ) (r : ℝ) (hr : ‖f‖ ≤ r) (he : f (q x) = (r : ℂ)) :
      S f x = (r : ℂ) := by
    let F := fun γ : G => S f (γ • x)
    have hc : Continuous F := (S f).continuous.comp (continuous_id.smul continuous_const)
    have hi : Integrable F μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbound (γ : G) : ‖F γ‖ ≤ r := by
      exact ((S f).norm_coe_le_norm _).trans ((S.norm_map f).le.trans hr)
    have hd : Continuous (fun γ : G => r - (F γ).re) :=
      continuous_const.sub (Complex.continuous_re.comp hc)
    have hz : ∫ γ : G, r - (F γ).re ∂μ = 0 := by
      have hir : Integrable (fun γ : G => (F γ).re) μ :=
        (Complex.continuous_re.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_sub (integrable_const r) hir]
      have heq : (∫ γ, F γ ∂μ) = (r : ℂ) := (hS f x).trans he
      rw [← RCLike.re_eq_complex_re, integral_re hi, heq]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg (μ := μ)
      (f := fun γ : G => r - (F γ).re)
      (fun γ => sub_nonneg.mpr ((Complex.re_le_norm _).trans (hbound γ)))
      (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
    have hevery := (hd.ae_eq_iff_eq μ continuous_zero).mp hae
    have ha := congrFun hevery (1 : G)
    have hb := hbound (1 : G)
    change r - (S f ((1 : G) • x)).re = 0 at ha
    change ‖S f ((1 : G) • x)‖ ≤ r at hb
    rw [one_smul] at ha hb
    apply Complex.ext
    · simpa using (sub_eq_zero.mp ha).symm
    · have hn := Complex.sq_norm (S f x)
      rw [Complex.normSq_apply] at hn
      have hs := sq_le_sq' (by linarith [norm_nonneg (S f x)] : -r ≤ ‖S f x‖) hb
      have hre : (S f x).re = r := by linarith
      rw [hre] at hn
      simp only [Complex.ofReal_im]
      nlinarith [sq_nonneg (S f x).im]
  have pull (f : B →ᵇ ℂ) (x : X) : S f x = f (q x) := by
    have h1 : S (1 : B →ᵇ ℂ) x = 1 := by
      simpa using peak x 1 1 (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1) |>.mpr (fun _ => by simp)) (by simp)
    let c := f (q x)
    let d := f - c • (1 : B →ᵇ ℂ)
    have dz : d (q x) = 0 := by simp [d,c]
    let M := ‖d‖
    let a : B → ℂ := fun b => ((M - ‖d b‖ : ℝ) : ℂ)
    have an (b : B) : ‖a b‖ = M - ‖d b‖ := by
      change ‖((M - ‖d b‖ : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (d.norm_coe_le_norm b))]
    have ab (b : B) : ‖a b‖ ≤ M := by rw [an]; linarith [norm_nonneg (d b)]
    let h := BoundedContinuousFunction.ofNormedAddCommGroup a
      (Complex.continuous_ofReal.comp (continuous_const.sub d.continuous.norm)) M ab
    have hh : ‖h‖ ≤ M := (BoundedContinuousFunction.norm_le (norm_nonneg d)).mpr ab
    have hq : h (q x) = (M : ℂ) := by change ((M - ‖d (q x)‖ : ℝ) : ℂ) = _; simp [dz]
    have hhd : ‖h + d‖ ≤ M := by
      apply (BoundedContinuousFunction.norm_le (norm_nonneg d)).mpr
      intro b
      change ‖a b + d b‖ ≤ M
      exact (norm_add_le _ _).trans (by rw [an]; linarith)
    have he := peak x (h+d) M hhd (by simp [hq,dz])
    have he' := peak x h M hh hq
    rw [map_add] at he
    change S h x + S d x = _ at he
    rw [he', add_eq_left] at he
    change S (f - c • 1) x = 0 at he
    simpa [map_sub, map_smul, h1, c, sub_eq_zero] using he
  intro f g
  ext x
  simp [pull]
