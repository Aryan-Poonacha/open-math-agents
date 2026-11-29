import OMAStatements.S_mo_159834

open Filter
open scoped Topology
namespace OMA.S_mo_159834

private def ramp (n : ℕ) (x : ℝ) := max 0 (min 1 (((n : ℝ)+1)*x+1))

private theorem leftZero (n : ℕ) (x : ℝ) (hx : ((n : ℝ)+1)*x+1 ≤ 0) :
    ramp n x = 0 := by
  exact max_eq_left (le_trans (min_le_right _ _) hx)

private theorem rightOne (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : ramp n x = 1 := by
  have h : 1 ≤ ((n : ℝ)+1)*x+1 := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hx]
  simp [ramp, min_eq_left h]

end OMA.S_mo_159834

open OMA.S_mo_159834 in
theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro claim
  have ep := claim ramp (fun n => by unfold ramp; fun_prop)
    (fun n x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    (fun x => by
      by_cases hx : 0 ≤ x
      · simpa [I, hx, rightOne _ _ hx] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      · have hx' := lt_of_not_ge hx
        obtain ⟨N, hN⟩ := exists_nat_gt (1/(-x))
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [eventually_ge_atTop N] with n hn
        simp only [I, if_neg hx]
        symm
        apply leftZero
        have h : (1 : ℝ) < (n : ℝ)*(-x) := (div_lt_iff₀ (neg_pos.mpr hx')).mp
          (lt_of_lt_of_le hN (by exact_mod_cast hn))
        linarith)
    (fun n => by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
      symm
      apply leftZero
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (le_trans hx (by norm_num))])
    (fun n => by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (rightOne n x hx).symm)
  let u : ℕ → ℝ := fun n => -(1 / ((n : ℝ)+1))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hz (n : ℕ) : ramp n (u n) = 0 := by
    apply leftZero
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    simp [u, hn]
  have hbad := (ep 0).1 u hu
  have hle : (1 : EReal) ≤ 0 := by simpa [hz, I] using hbad
  exact (not_le.mpr (zero_lt_one : (0 : EReal) < 1)) hle
