import OMAStatements.S_mo_461308

open Filter Set Metric OMA.S_mo_461308
open scoped Topology RealInnerProductSpace

private theorem projection_cos {n : ℕ} {x y p : EuclideanSpace ℝ (Fin n)}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hx : x ∉ L) (hy : y ∈ L) (hp : p ∈ L)
    (ho : x-p ∈ L.directionᗮ) :
    |Real.cos (InnerProductGeometry.angle (y-x) (p-x))| = ‖x-p‖/‖x-y‖ := by
  have hy' : x ≠ y := fun e => hx (e ▸ hy)
  have hp' : x ≠ p := fun e => hx (e ▸ hp)
  have hor : ⟪p-y,x-p⟫ = 0 := ho (p-y) (AffineSubspace.vsub_mem_direction hp hy)
  have hi : ⟪y-x,p-x⟫ = ‖x-p‖^2 := by
    calc
      _ = ⟪(p-y)+(x-p),x-p⟫ := by
        rw [show p-y+(x-p) = -(y-x) by abel, show x-p = -(p-x) by abel, inner_neg_neg]
      _ = _ := by rw [inner_add_left, hor, zero_add, real_inner_self_eq_norm_sq]
  rw [InnerProductGeometry.cos_angle, hi, norm_sub_rev y x, norm_sub_rev p x,
    abs_of_nonneg (by positivity)]
  field_simp [sub_ne_zero.mpr hy',sub_ne_zero.mpr hp']

private theorem between_limit {u : ℕ → ℝ} {b : ℝ} (h : Tendsto u atTop (𝓝 b)) :
    ∀ᶠ n in atTop, (0 ≤ b/2 ∧ b/2 ≤ u n) ∨ (u n ≤ b/2 ∧ b/2 ≤ 0) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · filter_upwards [h.eventually_lt_const (show b < b/2 by linarith)] with n hn
    exact Or.inr ⟨hn.le, by linarith⟩
  · filter_upwards with n
    simp [le_total 0 (u n)]
  · filter_upwards [h.eventually_const_lt (show b/2 < b by linarith)] with n hn
    exact Or.inl ⟨by linarith,hn.le⟩

theorem OMA.solution : type_of% @OMA.S_mo_461308.main := by
  intro n k _ _ M L _ _
  by_contra! h
  choose x hx hxL y hy hyL hmin p hp horth hsmall using
    fun j : ℕ => h (1/((j : ℝ)+1)) (by positivity)
  let r (j : ℕ) := ‖x j-y j‖
  have hr (j : ℕ) : 0 < r j := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hxL j (he ▸ hyL j))
  let U (j : ℕ) := (r j)⁻¹ • (x j-y j)
  let V (j : ℕ) := (r j)⁻¹ • (p j-y j)
  have unit (j : ℕ) : ‖U j‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr j))]
    exact inv_mul_cancel₀ (hr j).ne'
  have Urep (j : ℕ) : r j • U j = x j-y j := by
    simp [U, smul_smul, (hr j).ne']
  have hdiff (j : ℕ) : ‖U j-V j‖ = ‖x j-p j‖/r j := by
    dsimp only [U,V]
    rw [← smul_sub, show x j-y j-(p j-y j) = x j-p j by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr j)), div_eq_inv_mul]
  have limdiff : Tendsto (fun j => U j-V j) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    apply squeeze_zero (fun j => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [hdiff]
    exact (projection_cos (hxL j) (hyL j) (hp j) (horth j) ▸ hsmall j).le
  obtain ⟨u,hu,s,hs,hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq
    (fun j => mem_sphere_zero_iff_norm.mpr (unit j))
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hV : Tendsto (V ∘ s) atTop (𝓝 u) := by
    have hh := hlim.sub (limdiff.comp hs.tendsto_atTop)
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hh
  have huL : u ∈ L.direction := by
    apply L.direction.closed_of_finiteDimensional.mem_of_tendsto hV
    exact .of_forall fun j => L.direction.smul_mem _ (AffineSubspace.vsub_mem_direction (hp _) (hyL _))
  let z (j : ℕ) := (r (s j)/2) • u + y (s j)
  have hzL (j : ℕ) : z j ∈ L :=
    AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ huL) (hyL _)
  have hzR : ∀ᶠ j in atTop, z j ∈ rectangle M := by
    apply eventually_all.mpr
    intro i
    have hcoord := ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.tendsto.comp hlim)
    filter_upwards [between_limit hcoord] with j hj
    have he : r (s j)*U (s j) i = x (s j) i-y (s j) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (Urep (s j))
    have hy' := abs_le.mp (hy (s j) i)
    have hx' := abs_le.mp (hx (s j) i)
    change |r (s j)/2 * u i+y (s j) i| ≤ M i
    apply abs_le.mpr
    change (0 ≤ u i/2 ∧ u i/2 ≤ U (s j) i) ∨ (U (s j) i ≤ u i/2 ∧ u i/2 ≤ 0) at hj
    rcases hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₁ (hr (s j)).le,
        mul_le_mul_of_nonneg_left h₂ (hr (s j)).le, he,hy'.1, hx'.2]
    · constructor <;> nlinarith only [mul_le_mul_of_nonneg_left h₁ (hr (s j)).le,
        mul_le_mul_of_nonneg_left h₂ (hr (s j)).le, he,hx'.1, hy'.2]
  have hdist (j : ℕ) : dist (x (s j)) (z j) = r (s j) * ‖U (s j) - (1/2:ℝ) • u‖ := by
    rw [dist_eq_norm]
    have he : x (s j)-z j = r (s j) • (U (s j)-(1/2:ℝ) • u) := by
      rw [smul_sub,Urep,smul_smul]
      dsimp [z]
      rw [div_eq_mul_inv, one_div]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (hr _)]
  have hb : ∀ᶠ j in atTop, 1 ≤ ‖U (s j)-(1/2:ℝ) • u‖ := by
    filter_upwards [hzR] with j hj
    have hh := hmin (s j) (z j) hj (hzL j)
    rw [hdist,dist_eq_norm] at hh
    exact (le_of_mul_le_mul_left (by simpa only [mul_one] using hh :
      r (s j) * 1 ≤ r (s j)*_) (hr _))
  have hbad : 1 ≤ ‖u - (1/2:ℝ) • u‖ := ge_of_tendsto ((hlim.sub_const _).norm) hb
  have he : u-(1/2:ℝ) • u = (1/2:ℝ) • u := by
    nth_rw 1 [← one_smul ℝ u]
    rw [← sub_smul]; norm_num
  rw [he,norm_smul, hun] at hbad
  norm_num at hbad
