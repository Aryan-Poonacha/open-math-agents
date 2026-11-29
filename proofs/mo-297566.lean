import OMAStatements.S_mo_297566

open Set Filter Topology
noncomputable section
namespace Hyperbolic

private abbrev P := ℝ × ℝ
private def A (t : ℝ) := Real.smoothTransition (t+1)
private def B := Real.smoothTransition
private def velocity (p : P) := deriv A p.2 * p.1^2 - deriv B p.2 * p.1^3 / 2
private theorem smoothA {n : ℕ∞} : ContDiff ℝ n A := by unfold A; fun_prop
private theorem smoothB {n : ℕ∞} : ContDiff ℝ n B := Real.smoothTransition.contDiff
private theorem dA (x : ℝ) : HasDerivAt A (deriv A x) x :=
  ((smoothA (n := 1)).differentiable (by norm_num) x).hasDerivAt
private theorem dB (x : ℝ) : HasDerivAt B (deriv B x) x :=
  ((smoothB (n := 1)).differentiable (by norm_num) x).hasDerivAt
private theorem Azero {t : ℝ} (ht : 0 < t) : deriv A t = 0 := by
  have h : A =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact Real.smoothTransition.one_of_one_le (by linarith)
  simpa using h.deriv_eq
private theorem Bzero {t : ℝ} (ht : t < 0) : deriv B t = 0 := by
  have h : B =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with u hu
    exact Real.smoothTransition.zero_of_nonpos hu.le
  simpa using h.deriv_eq

private theorem endpoints {v : P → ℝ} (hv : Continuous v) {a b : ℝ} (hab : a < b)
    (curve : ℝ → ℝ) (hc : Continuous curve)
    (hder : ∀ t ∈ Ioo a b, HasDerivAt (fun t => v (curve t, t)) 0 t) :
    v (curve a, a) = v (curve b, b) := by
  have hcont : Continuous (fun t => v (curve t,t)) := hv.comp (hc.prodMk continuous_id)
  obtain ⟨t, ht, eqn⟩ := exists_deriv_eq_slope _ hab hcont.continuousOn
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
  rw [(hder t ht).deriv] at eqn
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp eqn.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm

private def X (s t : ℝ) := (1+s-A t)⁻¹
private def Y (s t : ℝ) := (Real.sqrt (s^2+B t))⁻¹

private theorem flow {v : P → ℝ} (hv : Continuous v)
    (along : ∀ (c : ℝ → ℝ) (t : ℝ), HasDerivAt c (velocity (c t,t)) t →
      HasDerivAt (fun u => v (c u,u)) 0 t) (s : ℝ) (hs : 0 < s) :
    v ((1+s)⁻¹, -1) = v ((Real.sqrt (s^2+1))⁻¹, 1) := by
  have hp (t : ℝ) : 0 < 1+s-A t := by
    dsimp [A]; linarith [Real.smoothTransition.le_one (t+1)]
  have hq (t : ℝ) : 0 < s^2+B t :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (Real.smoothTransition.nonneg _)
  have hX (t : ℝ) : HasDerivAt (X s) (deriv A t / (1+s-A t)^2) t := by
    unfold X
    convert! ((hasDerivAt_const t (1+s)).sub (dA t)).inv (hp t).ne' using 1 <;> simp
  have hY (t : ℝ) : HasDerivAt (Y s)
      (-(deriv B t / (2*Real.sqrt (s^2+B t))) / Real.sqrt (s^2+B t)^2) t := by
    unfold Y
    convert! (((hasDerivAt_const t (s^2)).add (dB t)).sqrt
      (hq t).ne').inv (Real.sqrt_pos.mpr (hq t)).ne' using 1 <;> simp
  have h₁ := endpoints hv (show (-1:ℝ) < 0 by norm_num) (X s)
    (continuous_iff_continuousAt.mpr (fun t => (hX t).continuousAt)) (by
      intro t ht
      apply along
      convert hX t using 1
      unfold velocity X
      rw [Bzero ht.2]
      simp [div_eq_mul_inv, inv_pow])
  have h₂ := endpoints hv (show (0:ℝ) < 1 by norm_num) (Y s)
    (continuous_iff_continuousAt.mpr (fun t => (hY t).continuousAt)) (by
      intro t ht
      apply along
      convert hY t using 1
      unfold velocity Y
      rw [Azero ht.1]
      field_simp [(Real.sqrt_pos.mpr (hq t)).ne'] <;> ring)
  have hA₁ : A (-1) = 0 := by norm_num [A, Real.smoothTransition.zero_of_nonpos]
  have hA₀ : A 0 = 1 := by simp [A, Real.smoothTransition.one_of_one_le]
  have hB₀ : B 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hB₁ : B 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  simp [X, hA₁, hA₀] at h₁
  simp [Y, hB₀, hB₁, Real.sqrt_sq hs.le] at h₂
  exact h₁.trans h₂

private theorem sameSlope {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (h : ∀ t > 0, f t = g t) : a = b := by
  have he : f =ᶠ[𝓝[>] 0] g := Filter.eventuallyEq_of_mem self_mem_nhdsWithin h
  have ht : f 0 = g 0 := tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  have hg' : HasDerivWithinAt f b (Ioi 0) 0 :=
    hg.hasDerivWithinAt.congr (fun t ht => h t ht) ht
  exact (hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hg'.Ici_of_Ioi.derivWithin (uniqueDiffWithinAt_Ici 0))

end Hyperbolic

open Hyperbolic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297566.main) := by
  intro all
  have hs (n : ℕ) : ContDiffOn ℝ n velocity univ := by
    apply ContDiff.contDiffOn
    have ha : ContDiff ℝ n (deriv A) := (smoothA (n := n+1)).deriv'
    have hb : ContDiff ℝ n (deriv B) := (smoothB (n := n+1)).deriv'
    unfold velocity; fun_prop
  obtain ⟨u, hu, hDu, h⟩ := all univ univ_nonempty isOpen_univ convex_univ
    velocity (fun _ => 1/2) (fun _ => 0) (fun n => ⟨hs n, contDiffOn_const, contDiffOn_const⟩)
    (fun _ _ => by norm_num)
  let ex : P := (1,0)
  let ey : P := (0,1)
  let H := fderiv ℝ (fderiv ℝ u)
  let v (p : P) := fderiv ℝ u p ex
  have dx (p : P) := (differentiableOn_univ.mp hDu p).hasFDerivAt
  have chain (g : ℝ → P) (t : ℝ) (q : P) (hg : HasDerivAt g q t) :
      HasDerivAt (fun r => v (g r)) (H (g t) q ex) t := by
    have h₁ := (dx (g t)).comp_hasDerivAt t hg
    simpa [v, H] using h₁.clm_apply (hasDerivAt_const t ex)
  have hv : Continuous v := (differentiableOn_univ.mp hDu).continuous.clm_apply continuous_const
  have along (c : ℝ → ℝ) (t : ℝ) (hc : HasDerivAt c (velocity (c t,t)) t) :
      HasDerivAt (fun r => v (c r,r)) 0 t := by
    have Hc := chain _ t _ (hc.prodMk (hasDerivAt_id t))
    have e : (velocity (c t,t), (1:ℝ)) = velocity (c t,t) • ex + ey := by ext <;> simp [ex, ey]
    rw [e, map_add, map_smul] at Hc
    have eqn := (h (c t,t) (mem_univ _)).1
    norm_num [ex, ey, H, Pi.add_apply, Pi.smul_apply] at Hc eqn ⊢
    convert Hc using 1
    linarith
  let g (s : ℝ) : P := ((1+s)⁻¹, -1)
  let q (s : ℝ) : P := ((Real.sqrt (s^2+1))⁻¹, 1)
  have hg : HasDerivAt g (-ex) 0 := by
    have hd := ((hasDerivAt_const 0 (1:ℝ)).add (hasDerivAt_id (0:ℝ))).inv (by norm_num)
    simpa [g, ex] using hd.prodMk (hasDerivAt_const 0 (-1:ℝ))
  have hq : HasDerivAt q 0 0 := by
    have hd := ((((hasDerivAt_id (0:ℝ)).pow 2).add_const 1).sqrt (by norm_num)).inv (by norm_num)
    change HasDerivAt q ((0:ℝ),(0:ℝ)) 0
    simpa [q] using hd.prodMk (hasDerivAt_const 0 (1:ℝ))
  have eqn := sameSlope (chain g 0 _ hg) (chain q 0 _ hq) (flow hv along)
  have hpos := (h ((1:ℝ), (-1:ℝ)) (mem_univ _)).2 ex (by simp [ex])
  have hm : H (g 0) (-ex) ex = -H (g 0) ex ex := by simp
  rw [hm] at eqn
  simp [g, q, H, ex] at eqn hpos
  linarith
