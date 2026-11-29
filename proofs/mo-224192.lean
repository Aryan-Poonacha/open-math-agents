import OMAStatements.S_mo_224192

open OMA.S_mo_224192 Set

private theorem sinHalf (j : ℕ) : Real.sin (2*index j*Real.pi*(1/2)) = 0 := by
  convert! Real.sin_nat_mul_pi (j+1) using 2
  push_cast
  unfold index
  ring

private theorem sinDoubleHalf (j : ℕ) : Real.sin (4*Real.pi*index j*(1/2)) = 0 := by
  convert! Real.sin_nat_mul_pi (2*(j+1)) using 2
  push_cast
  unfold index
  ring

private theorem pairHalf (p : ℕ × ℕ) : pairTerm (1/2) (index p.1 + index p.2) (index p.1) = 0 := by
  have step (j : ℕ) : Real.sin (2*Real.pi*index j*(1/2)) = 0 := by
    simpa only [mul_comm Real.pi (index j),mul_left_comm,mul_assoc] using sinHalf j
  have h1 : Real.sin (2*Real.pi*(index p.1 + index p.2 - index p.1)*(1/2)) = 0 := by
    rw [add_sub_cancel_left]
    exact step _
  have h2 : Real.sin (2*Real.pi*(index p.1 + index p.2 + index p.1)*(1/2)) = 0 := by
    convert! Real.sin_nat_mul_pi (2*p.1+p.2+3) using 2
    push_cast
    unfold index
    ring
  simp only [pairTerm,h1,h2,zero_div,add_zero]

private theorem cosineBound : 0 ≤
    (∑' j : ℕ, Real.cos (2*index j*Real.pi*(1/2))/(index j)^2) +
    (∑' j : ℕ, 1/(index j)^2) := by
  have hz : Summable (fun j : ℕ => 1/(index j)^2) := by
    simpa [index] using (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hc : Summable (fun j : ℕ => Real.cos (2*index j*Real.pi*(1/2))/(index j)^2) := by
    apply Summable.of_norm_bounded hz
    intro j
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (index j))]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
  rw [← hc.tsum_add hz]
  apply tsum_nonneg
  intro j
  rw [← add_div]
  exact div_nonneg (by linarith [Real.neg_one_le_cos (2*index j*Real.pi*(1/2))]) (sq_nonneg _)

private theorem displayedNegative : displayed (1/2) < 0 := by
  unfold displayed
  simp only [sinHalf,sinDoubleHalf,pairHalf,zero_div,tsum_zero,mul_zero,sub_zero,add_zero]
  have hp : 0 < Real.pi^2 := by positivity
  have hh := cosineBound
  have harg (j : ℕ) : 2*index j*Real.pi*(1/2) = Real.pi * index j := by ring
  simp only [harg] at hh
  field_simp [Real.pi_ne_zero]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_224192.main := by
  intro h
  have hn (n : ℤ) : (1/2:ℝ) ≠ n := by
    intro hn
    have h1 : (0:ℝ) < n := by linarith
    have h2 : (n:ℝ) < 1 := by linarith
    have h3 : (0:ℤ) < n := by exact_mod_cast h1
    have h4 : n < (1:ℤ) := by exact_mod_cast h2
    omega
  have zeroInt : (∫ x in (0:ℝ)..(1/2:ℝ), Int.fract x * (⌊x⌋ : ℝ)) = 0 := by
    have eq : EqOn (fun x : ℝ => Int.fract x * (⌊x⌋ : ℝ)) (fun _ => 0) (uIcc 0 (1/2)) := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      intro x hx
      simp [Int.floor_eq_zero_iff.mpr ⟨hx.1,lt_of_le_of_lt hx.2 (by norm_num)⟩]
    rw [intervalIntegral.integral_congr eq]
    simp
  exact displayedNegative.ne ((h _ hn).trans zeroInt)
