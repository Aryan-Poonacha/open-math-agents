import OMAStatements.S_mo_164141

open MeasureTheory Set Filter OMA.S_mo_164141

namespace SobolevExample

private noncomputable def spike (k x : ℝ) : ℝ :=
  (Ioc 0 k⁻¹).indicator (fun _ => k) x

private lemma integral_step (k x c : ℝ) :
    (∫ t in Ioc 0 x, (Ioc 0 k⁻¹).indicator (fun _ => c) t) =
      max (min x k⁻¹) 0 * c := by
  rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self,
      setIntegral_const, Real.volume_real_Ioc, sub_zero, smul_eq_mul]

private lemma height (k x : ℝ) (hk : 0 < k) :
    0 ≤ primitive 0 (spike k) x ∧ primitive 0 (spike k) x ≤ 1 := by
  simp only [primitive, zero_add, spike, integral_step]
  constructor
  · exact mul_nonneg (le_max_right _ _) hk.le
  · calc
      _ ≤ k⁻¹ * k := mul_le_mul_of_nonneg_right (max_le (min_le_right _ _) (inv_nonneg.mpr hk.le)) hk.le
      _ = 1 := inv_mul_cancel₀ hk.ne'

private lemma mass (k c : ℝ) (hk : 1 ≤ k) :
    (∫ x in domain, (Ioc 0 k⁻¹).indicator (fun _ => c) x) = k⁻¹ * c := by
  have hpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hinv : k⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hk
  rw [domain, integral_step, min_eq_right (hinv.trans (by linarith [Real.pi_gt_three])),
    max_eq_left (inv_nonneg.mpr hpos.le)]

private lemma sq_mass (k : ℝ) (hk : 1 ≤ k) :
    (∫ x in domain, (spike k x)^2) = k := by
  have heq : (fun x => (spike k x)^2) = (Ioc 0 k⁻¹).indicator (fun _ => k^2) := by
    funext x
    by_cases hx : x ∈ Ioc 0 k⁻¹ <;> simp [spike, hx]
  change (∫ x in domain, (fun t => (spike k t)^2) x) = k
  rw [heq, mass _ _ hk]
  field_simp [show k ≠ 0 by linarith]

private lemma unit_mass : (∫ _ : ℝ in domain, (1 : ℝ)) = Real.pi := by
  simp [domain, setIntegral_const, Real.volume_real_Ioc_of_le Real.pi_pos.le]

end SobolevExample

open SobolevExample

theorem OMA.solution : type_of% @OMA.S_mo_164141.main := by
  let k : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hk (n : ℕ) : 1 ≤ k n := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp (n : ℕ) : 0 < k n := lt_of_lt_of_le zero_lt_one (hk n)
  letI : IsFiniteMeasure (volume.restrict domain) := by unfold domain; infer_instance
  have hm (n : ℕ) : MemLp (spike (k n)) 2 (volume.restrict domain) :=
    memLp_indicator_const _ measurableSet_Ioc _ (Or.inr (measure_ne_top _ _))
  have hn : Tendsto (fun n => sobolevNorm 0 (spike (k n))) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => Real.sqrt (n : ℝ)) (fun n => ?_)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    unfold sobolevNorm
    apply Real.sqrt_le_sqrt
    rw [sq_mass _ (hk n)]
    have h : 0 ≤ ∫ x in domain, (primitive 0 (spike (k n)) x)^2 := integral_nonneg fun x => sq_nonneg _
    dsimp [k] at h ⊢
    linarith
  constructor
  · intro h
    obtain ⟨n, hn'⟩ := ((h (fun _ => 0) (fun n => spike (k n)) hm hn).eventually_gt_atTop Real.pi).exists
    have hbound : (∫ x in domain, (primitive 0 (spike (k n)) x)^2) ≤ ∫ _ : ℝ in domain, (1 : ℝ) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (integrable_const _)
      apply ae_of_all
      intro x
      obtain ⟨h0,h1⟩ := height (k n) x (hp n)
      change (primitive 0 (spike (k n)) x)^2 ≤ 1
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    rw [unit_mass] at hbound
    dsimp only at hn'
    linarith [Real.pi_pos]
  · intro h
    obtain ⟨n, hn'⟩ := ((h (fun _ => 0) (fun n => spike (k n)) hm hn).eventually_gt_atTop (Real.pi + 1)).exists
    have hint := (hm n).integrable (by norm_num)
    have hbound : (∫ x in domain, Real.sqrt ((spike (k n) x)^2 + (primitive 0 (spike (k n)) x)^2)) ≤
        ∫ x in domain, (1 + spike (k n) x) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => Real.sqrt_nonneg _) ((integrable_const (1 : ℝ)).add hint)
      apply ae_of_all
      intro x
      obtain ⟨h0,h1⟩ := height (k n) x (hp n)
      have hs : 0 ≤ spike (k n) x := by
        by_cases hx : x ∈ Ioc 0 (k n)⁻¹ <;> simp [spike, hx, (hp n).le]
      change Real.sqrt ((spike (k n) x)^2 + (primitive 0 (spike (k n)) x)^2) ≤ 1 + spike (k n) x
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    rw [integral_add (integrable_const (1 : ℝ)) hint, unit_mass] at hbound
    have hv : (∫ x in domain, spike (k n) x) = 1 := (mass _ _ (hk n)).trans (inv_mul_cancel₀ (hp n).ne')
    rw [hv] at hbound
    exact (not_lt_of_ge hbound) hn'
