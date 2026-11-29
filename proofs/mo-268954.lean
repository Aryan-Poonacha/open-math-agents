import OMAStatements.S_mo_268954

open MeasureTheory Filter Topology

namespace OMA.P_mo_268954

theorem wint {e t : ℝ} (he : e = -1 / 2 ∨ 0 ≤ e) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => (t ^ 2 - r ^ 2) ^ e * r) volume 0 t := by
  rcases he with rfl | he
  · have hg : IntervalIntegrable
        (fun r : ℝ => (t * t ^ (-1 / 2 : ℝ)) * (t - r) ^ (-1 / 2 : ℝ)) volume 0 t := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)
        (a := t) (b := 0)).comp_sub_left t
      simp only [sub_self, sub_zero] at h
      exact h.const_mul _
    refine hg.mono_fun' ?_ ?_
    · exact (((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).mul
        measurable_id).aestronglyMeasurable
    · rw [Set.uIoc_of_le ht.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      rcases eq_or_lt_of_le hr.2 with h1 | h1
      · subst h1
        show ‖(r ^ 2 - r ^ 2) ^ (-1 / 2 : ℝ) * r‖ ≤ r * r ^ (-1 / 2 : ℝ) * (r - r) ^ (-1 / 2 : ℝ)
        rw [sub_self, sub_self, Real.zero_rpow (by norm_num), zero_mul, mul_zero, norm_zero]
      · have h2 : 0 < t * (t - r) := mul_pos ht (by linarith)
        have h3 : t * (t - r) ≤ t ^ 2 - r ^ 2 := by nlinarith [hr.1]
        have h4 := Real.rpow_le_rpow_of_nonpos h2 h3 (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
        rw [Real.mul_rpow ht.le (by linarith)] at h4
        have h5 : 0 ≤ (t ^ 2 - r ^ 2) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (h2.le.trans h3) _
        have h6 : 0 ≤ t ^ (-1 / 2 : ℝ) * (t - r) ^ (-1 / 2 : ℝ) :=
          mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _)
        show ‖(t ^ 2 - r ^ 2) ^ (-1 / 2 : ℝ) * r‖ ≤ t * t ^ (-1 / 2 : ℝ) * (t - r) ^ (-1 / 2 : ℝ)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h5 hr.1.le)]
        calc (t ^ 2 - r ^ 2) ^ (-1 / 2 : ℝ) * r
            ≤ (t ^ (-1 / 2 : ℝ) * (t - r) ^ (-1 / 2 : ℝ)) * t :=
              mul_le_mul h4 hr.2 hr.1.le h6
          _ = t * t ^ (-1 / 2 : ℝ) * (t - r) ^ (-1 / 2 : ℝ) := by ring
  · exact (((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr he).mul
      continuous_id).intervalIntegrable 0 t

end OMA.P_mo_268954

open OMA.P_mo_268954 OMA.S_mo_268954 in
theorem OMA.solution : type_of% @OMA.S_mo_268954.main := by
  intro m hm D hD _ P hP φ hφ
  have hcont : ContinuousOn φ D := (hφ 0).continuousOn
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD P hP
  have hcb : Metric.closedBall P (R / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall P (R / 2)).exists_bound_of_continuousOn (hcont.mono hcb)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |1 / omega m| * (M *
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere).real Set.univ) := ⟨_, rfl⟩
  have hQ : ∀ r : ℝ, 0 ≤ r → r ≤ R / 2 → |Q φ P r| ≤ K := by
    intro r hr0 hr
    rw [hK]
    unfold Q
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun β => hM _ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr0, norm_eq_of_mem_sphere β, mul_one]
    exact hr
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hQ 0 le_rfl (by linarith))
  refine Asymptotics.IsBigO.of_bound (|1 / ((m - 2).factorial : ℝ)| * K) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 2 by linarith)] with t ht
  have he : ((m : ℝ) - 3) / 2 = -1 / 2 ∨ 0 ≤ ((m : ℝ) - 3) / 2 := by
    rcases Nat.eq_or_lt_of_le hm with h | h
    · left
      rw [← h]
      norm_num
    · right
      have h3 : (3 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  have hw0 : ∀ r : ℝ, 0 ≤ r → r ≤ t → 0 ≤ (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r :=
    fun r h0 h1 => mul_nonneg (Real.rpow_nonneg (by nlinarith) _) h0
  have hint := wint he ht.1
  have h1 : ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r * Q φ P r‖
      ≤ ∫ r in (0 : ℝ)..t, K * ((t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1.le ?_ (hint.const_mul K)
    refine Eventually.of_forall fun r hr => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw0 r hr.1.le hr.2), mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ r hr.1.le (hr.2.trans ht.2.le)) (hw0 r hr.1.le hr.2)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 : 0 ≤ ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r :=
    intervalIntegral.integral_nonneg ht.1.le fun r hr => hw0 r hr.1 hr.2
  unfold v
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs
    (∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r), abs_of_nonneg h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
