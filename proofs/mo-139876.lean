import OMAStatements.S_mo_139876

open Set MeasureTheory OMA.S_mo_139876
open scoped NNReal ENNReal

private def unitNormal (u : ℝ × ℝ) := u.1^2 + u.2^2 = 1
private def body : Set (ℝ × ℝ) := {x | ∀ u, unitNormal u → proj u x ≤ 10+u.1^3}

private lemma bounds {u : ℝ × ℝ} (h : unitNormal u) :
    |u.1| ≤ 1 ∧ |u.2| ≤ 1 ∧ |u.1^3| ≤ 1 := by
  unfold unitNormal at h
  have ha : |u.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2]) zero_le_one
  have hb : |u.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1]) zero_le_one
  exact ⟨ha,hb, by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha⟩

private lemma compact_body : IsCompact body := by
  have closed : IsClosed body := by
    simp only [body, Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    apply isClosed_iInter
    intro _
    exact isClosed_le (by unfold proj; fun_prop) continuous_const
  apply (isCompact_Icc (a := ((-11,-11) : ℝ × ℝ)) (b := (11,11))).of_isClosed_subset closed
  intro x hx
  have hr := hx (1,0) (by norm_num [unitNormal])
  have hl := hx (-1,0) (by norm_num [unitNormal])
  have ht := hx (0,1) (by norm_num [unitNormal])
  have hb := hx (0,-1) (by norm_num [unitNormal])
  norm_num [proj] at hr hl ht hb
  change (-11 ≤ x.1 ∧ -11 ≤ x.2) ∧ (x.1 ≤ 11 ∧ x.2 ≤ 11)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma convex_body : Convex ℝ body := by
  intro x hx y hy a b ha hb hab u hu
  calc
    proj u (a • x + b • y) = a*proj u x + b*proj u y := by
      change u.1*(a*x.1+b*y.1) + u.2*(a*x.2+b*y.2) = _
      unfold proj
      ring
    _ ≤ a*(10+u.1^3)+b*(10+u.1^3) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha) (mul_le_mul_of_nonneg_left (hy u hu) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

private lemma interior_body : (interior body).Nonempty := by
  let box := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
  have sub : box ⊆ body := by
    intro x hx u hu
    obtain ⟨ha,hb,hc⟩ := bounds hu
    have hx₁ : |x.1| ≤ 1 := abs_le.mpr ⟨hx.1.1.le,hx.1.2.le⟩
    have hx₂ : |x.2| ≤ 1 := abs_le.mpr ⟨hx.2.1.le,hx.2.2.le⟩
    calc
      proj u x ≤ |u.1*x.1| + |u.2*x.2| := add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ 1*1+1*1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ha hx₁ (abs_nonneg _) zero_le_one)
          (mul_le_mul hb hx₂ (abs_nonneg _) zero_le_one)
      _ ≤ _ := by linarith [(abs_le.mp hc).1]
  exact ⟨(0,0), interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo) (by norm_num [box])⟩

private def contact (u : ℝ × ℝ) : ℝ × ℝ :=
  ((10-2*u.1^3)*u.1 + 3*u.1^2, (10-2*u.1^3)*u.2)

private lemma touches {u : ℝ × ℝ} (hu : unitNormal u) :
    contact u ∈ body ∧ proj u (contact u) = 10+u.1^3 := by
  constructor
  · intro v hv
    obtain ⟨ha,_,h3⟩ := bounds hu
    obtain ⟨hc,_,_⟩ := bounds hv
    have gap : 10+v.1^3 - proj v (contact u) =
        (5-u.1^3+v.1+2*u.1)*(v.1-u.1)^2 + (5-u.1^3)*(v.2-u.2)^2 := by
      dsimp [contact,proj]
      unfold unitNormal at hu hv
      linear_combination -(5-u.1^3)*hu - (5-u.1^3)*hv
    have h₁ : 0 ≤ 5-u.1^3+v.1+2*u.1 := by
      linarith [(abs_le.mp ha).1, (abs_le.mp hc).1, (abs_le.mp h3).2]
    have h₂ : 0 ≤ 5-u.1^3 := by linarith [(abs_le.mp h3).2]
    exact sub_nonneg.mp (gap ▸ add_nonneg (mul_nonneg h₁ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _)))
  · dsimp [proj,contact]
    unfold unitNormal at hu
    linear_combination (10-2*u.1^3)*hu

private lemma extrema (u : ℝ × ℝ) (hu : unitNormal u) :
    IsLeast (proj u '' body) (u.1^3-20/2) ∧ IsGreatest (proj u '' body) (u.1^3+20/2) := by
  have hn : unitNormal (-u) := by simpa [unitNormal] using hu
  obtain ⟨hz,he⟩ := touches hu
  obtain ⟨hz',he'⟩ := touches hn
  have neg_proj (x : ℝ × ℝ) : proj (-u) x = -proj u x := by simp [proj]; ring
  rw [neg_proj] at he'
  change -proj u (contact (-u)) = 10 + (-u.1)^3 at he'
  rw [show (-u.1)^3 = -u.1^3 by ring] at he'
  constructor
  · refine ⟨⟨_,hz',by linarith⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have lo := hx (-u) hn
    rw [neg_proj] at lo
    change -proj u x ≤ 10+(-u.1)^3 at lo
    rw [show (-u.1)^3 = -u.1^3 by ring] at lo
    linarith
  · refine ⟨⟨_,hz,by linarith⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    linarith [hx u hu]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139876.main) := by
  intro claim
  obtain ⟨μ,c,hc,_,strip⟩ := claim body 20 (fun u => u.1^3) compact_body convex_body
    interior_body (by norm_num) extrema
  have moment (u : ℝ × ℝ) (hu : unitNormal u) :
      Integrable (proj u) μ ∧ (∫ x, proj u x ∂μ) = (c:ℝ)*20*u.1^3 := by
    let m := u.1^3
    have meas : Measurable (proj u) := by unfold proj; fun_prop
    have dist : μ.map (proj u) = c • volume.restrict (Icc (m-10) (m+10)) := by
      symm
      apply Measure.ext_of_Ioc
      intro a b _
      rw [Measure.map_apply meas measurableSet_Ioc, strip u hu a b,
        Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc]
      norm_num [m, ENNReal.smul_def]
    have intId : Integrable (id : ℝ → ℝ) (μ.map (proj u)) := by
      rw [dist]
      apply Integrable.smul_measure_nnreal
      exact continuous_id.integrableOn_Icc
    refine ⟨intId.comp_measurable meas, ?_⟩
    calc
      (∫ x, proj u x ∂μ) = ∫ t : ℝ, t ∂μ.map (proj u) :=
        (integral_map (f := id) meas.aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [dist, integral_smul_nnreal_measure, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (show m-10 ≤ m+10 by linarith),
          integral_id]
        simp [m, NNReal.smul_def]
        ring
  obtain ⟨ix,ex⟩ := moment (1,0) (by norm_num [unitNormal])
  obtain ⟨iy,ey⟩ := moment (0,1) (by norm_num [unitNormal])
  obtain ⟨_,ez⟩ := moment (3/5,4/5) (by norm_num [unitNormal])
  have ix' : Integrable (fun x : ℝ × ℝ => x.1) μ := by
    rwa [show proj (1,0) = (fun x : ℝ × ℝ => x.1) by funext x; simp [proj]] at ix
  have iy' : Integrable (fun x : ℝ × ℝ => x.2) μ := by
    rwa [show proj (0,1) = (fun x : ℝ × ℝ => x.2) by funext x; simp [proj]] at iy
  norm_num [proj] at ex ey ez
  rw [integral_add (ix'.const_mul (3/5)) (iy'.const_mul (4/5)),
    integral_const_mul, integral_const_mul, ex, ey] at ez
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  linarith
