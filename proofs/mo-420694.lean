import OMAStatements.S_mo_420694

namespace OMA.P_mo_420694

open Real

theorem cos_le_poly {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      have hd : deriv (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) y
          = -y + y ^ 3 / 6 + sin y := by
        simp (disch := fun_prop)
        ring
      rw [hd]
      have := sin_gt_sub_cube hy
      linarith
  have h : 1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24 - cos 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [cos_zero] at h
  norm_num at h
  linarith

theorem sin_le_poly {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      have hd : deriv (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y) y
          = 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y := by
        simp (disch := fun_prop)
        ring
      rw [hd]
      have := cos_le_poly hy.le
      linarith
  have h : (0 : ℝ) - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 5 / 120 - sin 0
      ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - sin x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [sin_zero] at h
  norm_num at h
  linarith

theorem sinsq_enclose {x L U : ℝ} (hL : 0 ≤ L) (hLx : L ≤ x) (hxU : x ≤ U)
    (hlo : 0 ≤ L - U ^ 3 / 6) :
    (L - U ^ 3 / 6) ^ 2 ≤ sin x ^ 2 ∧ sin x ^ 2 ≤ (U - L ^ 3 / 6 + U ^ 5 / 120) ^ 2 := by
  have hx0 : 0 ≤ x := hL.trans hLx
  have h3 : x ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hx0 hxU 3
  have h3' : L ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hL hLx 3
  have h5 : x ^ 5 ≤ U ^ 5 := pow_le_pow_left₀ hx0 hxU 5
  have hs1 : x - x ^ 3 / 6 ≤ sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (sin_gt_sub_cube h).le
  have hs2 := sin_le_poly hx0
  have ha : L - U ^ 3 / 6 ≤ sin x := by linarith
  have hb : sin x ≤ U - L ^ 3 / 6 + U ^ 5 / 120 := by linarith
  exact ⟨pow_le_pow_left₀ hlo ha 2, pow_le_pow_left₀ (hlo.trans ha) hb 2⟩

theorem sq_shift (a : ℝ) (c : ℤ) : sin (a - c * π) ^ 2 = sin a ^ 2 := by
  rw [sin_sub_int_mul_pi, mul_pow]
  rcases Int.even_or_odd c with h | h <;> simp [h.neg_one_zpow]

theorem sq_shift' (a : ℝ) (c : ℤ) : sin (c * π - a) ^ 2 = sin a ^ 2 := by
  rw [← neg_sub, sin_neg, neg_sq, sq_shift]

theorem v55 : (0.92 : ℝ) ≤ (2 : ℝ) ^ 55 * sin ((823115974 : ℕ) : ℝ) ^ 2 ∧
    (2 : ℝ) ^ 55 * sin ((823115974 : ℕ) : ℝ) ^ 2 ≤ 0.93 := by
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  obtain ⟨h1, h2⟩ := sinsq_enclose
    (x := ((823115974 : ℕ) : ℝ) - ((262005952 : ℤ) : ℝ) * π)
    (L := 0.00000000507) (U := 0.00000000508)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [sq_shift] at h1 h2
  have hpos : (0 : ℝ) ≤ 2 ^ 55 := by positivity
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 hpos),
    le_trans (mul_le_mul_of_nonneg_left h2 hpos) (by norm_num)⟩

theorem v11 : (0.64 : ℝ) ≤ (2 : ℝ) ^ 11 * sin ((823116018 : ℕ) : ℝ) ^ 2 ∧
    (2 : ℝ) ^ 11 * sin ((823116018 : ℕ) : ℝ) ^ 2 ≤ 0.65 := by
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  obtain ⟨h1, h2⟩ := sinsq_enclose
    (x := ((823116018 : ℕ) : ℝ) - ((262005966 : ℤ) : ℝ) * π)
    (L := 0.0177028) (U := 0.0177029)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [sq_shift] at h1 h2
  have hpos : (0 : ℝ) ≤ 2 ^ 11 := by positivity
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 hpos),
    le_trans (mul_le_mul_of_nonneg_left h2 hpos) (by norm_num)⟩

theorem v2 : (0.6265 : ℝ) ≤ (2 : ℝ) ^ 2 * sin ((823116027 : ℕ) : ℝ) ^ 2 ∧
    (2 : ℝ) ^ 2 * sin ((823116027 : ℕ) : ℝ) ^ 2 ≤ 0.6275 := by
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  obtain ⟨h1, h2⟩ := sinsq_enclose
    (x := ((262005969 : ℤ) : ℝ) * π - ((823116027 : ℕ) : ℝ))
    (L := 0.407075) (U := 0.407076)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [sq_shift'] at h1 h2
  have hpos : (0 : ℝ) ≤ 2 ^ 2 := by positivity
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 hpos),
    le_trans (mul_le_mul_of_nonneg_left h2 hpos) (by norm_num)⟩

theorem v1 : (0.62 : ℝ) ≤ (2 : ℝ) ^ 1 * sin ((823116028 : ℕ) : ℝ) ^ 2 ∧
    (2 : ℝ) ^ 1 * sin ((823116028 : ℕ) : ℝ) ^ 2 ≤ 0.625 := by
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  obtain ⟨h1, h2⟩ := sinsq_enclose
    (x := ((823116028 : ℕ) : ℝ) - ((262005969 : ℤ) : ℝ) * π)
    (L := 0.592924) (U := 0.592925)
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [sq_shift] at h1 h2
  have hpos : (0 : ℝ) ≤ 2 ^ 1 := by positivity
  exact ⟨le_trans (by norm_num) (mul_le_mul_of_nonneg_left h1 hpos),
    le_trans (mul_le_mul_of_nonneg_left h2 hpos) (by norm_num)⟩

theorem v0 : (0.99 : ℝ) ≤ (2 : ℝ) ^ 0 * sin ((823116029 : ℕ) : ℝ) ^ 2 ∧
    (2 : ℝ) ^ 0 * sin ((823116029 : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  have hy0 : 0 ≤ ((823116029 : ℕ) : ℝ) - ((262005969 : ℤ) : ℝ) * π - π / 2 := by
    push_cast; linarith
  have hy1 : ((823116029 : ℕ) : ℝ) - ((262005969 : ℤ) : ℝ) * π - π / 2 ≤ 0.0222 := by
    push_cast; linarith
  have h1 := sin_sq_le_sq (x := ((823116029 : ℕ) : ℝ) - ((262005969 : ℤ) : ℝ) * π - π / 2)
  have h2 := pow_le_pow_left₀ hy0 hy1 2
  rw [sin_sub_pi_div_two, neg_sq, cos_sq', sq_shift] at h1
  have h3 : (0.0222 : ℝ) ^ 2 ≤ 0.01 := by norm_num
  rw [pow_zero, one_mul]
  exact ⟨by linarith, sin_sq_le_one _⟩

theorem scale (n j k : ℕ) (hk : n + j = k) :
    sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n = ((2 : ℝ) ^ j * sin (n : ℝ) ^ 2) / (2 : ℝ) ^ k := by
  rw [← hk, pow_add]; field_simp

theorem memS (n j k : ℕ) (hk : n + j = k) (h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j * sin (n : ℝ) ^ 2)
    (h2 : (2 : ℝ) ^ j * sin (n : ℝ) ^ 2 ≤ 1) :
    sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n ∈
      Set.range (fun n : ℕ => sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
        Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k) := by
  refine ⟨⟨n, rfl⟩, ?_⟩
  have hpos : (0 : ℝ) ≤ 2 ^ k := by positivity
  have e : (1 : ℝ) / 2 ^ (k + 1) = (1 / 2) / 2 ^ k := by rw [pow_succ]; field_simp
  rw [scale n j k hk, e]
  exact ⟨div_le_div_of_nonneg_right h1 hpos, div_le_div_of_nonneg_right h2 hpos⟩

theorem ltS (n j n' j' k : ℕ) (hk : n + j = k) (hk' : n' + j' = k)
    (h : (2 : ℝ) ^ j * sin (n : ℝ) ^ 2 < (2 : ℝ) ^ j' * sin (n' : ℝ) ^ 2) :
    sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n < sin (n' : ℝ) ^ 2 / (2 : ℝ) ^ n' := by
  rw [scale n j k hk, scale n' j' k hk']
  exact div_lt_div_of_pos_right h (by positivity)

theorem five (S : Set ℝ) (a b c d e : ℝ) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) : 5 ≤ S.encard := by
  have hinj : Function.Injective ![a, b, c, d, e] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hsub : Set.range ![a, b, c, d, e] ⊆ S := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  have h5 : (5 : ℕ∞) ≤ (Set.range ![a, b, c, d, e]).encard := by
    simpa using hinj.encard_range
  exact h5.trans (Set.encard_le_encard hsub)

theorem natCase : ¬ ∀ k : ℕ,
    (Set.range (fun n : ℕ => sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
      Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k)).encard < 5 := by
  intro h
  have e1 : (823116028 : ℕ) + 1 = 823116029 := by norm_num
  have e2 : (823116027 : ℕ) + 2 = 823116029 := by norm_num
  have e11 : (823116018 : ℕ) + 11 = 823116029 := by norm_num
  have e55 : (823115974 : ℕ) + 55 = 823116029 := by norm_num
  have e0 : (823116029 : ℕ) + 0 = 823116029 := by norm_num
  have h5 := five _ _ _ _ _ _
    (ltS 823116028 1 823116027 2 823116029 e1 e2
      (v1.2.trans_lt (lt_of_lt_of_le (by norm_num) v2.1)))
    (ltS 823116027 2 823116018 11 823116029 e2 e11
      (v2.2.trans_lt (lt_of_lt_of_le (by norm_num) v11.1)))
    (ltS 823116018 11 823115974 55 823116029 e11 e55
      (v11.2.trans_lt (lt_of_lt_of_le (by norm_num) v55.1)))
    (ltS 823115974 55 823116029 0 823116029 e55 e0
      (v55.2.trans_lt (lt_of_lt_of_le (by norm_num) v0.1)))
    (memS 823116028 1 823116029 e1 (le_trans (by norm_num) v1.1) (le_trans v1.2 (by norm_num)))
    (memS 823116027 2 823116029 e2 (le_trans (by norm_num) v2.1) (le_trans v2.2 (by norm_num)))
    (memS 823116018 11 823116029 e11 (le_trans (by norm_num) v11.1)
      (le_trans v11.2 (by norm_num)))
    (memS 823115974 55 823116029 e55 (le_trans (by norm_num) v55.1)
      (le_trans v55.2 (by norm_num)))
    (memS 823116029 0 823116029 e0 (le_trans (by norm_num) v0.1) v0.2)
  exact absurd (h 823116029) (not_lt.mpr h5)

theorem intCase : ¬ ∀ k : ℤ,
    (Set.range (fun n : ℤ => sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
      Set.Icc (1 / (2 : ℝ) ^ (k + 1)) (1 / (2 : ℝ) ^ k)).encard < 5 := by
  intro h
  apply natCase
  intro k
  refine lt_of_le_of_lt (Set.encard_le_encard ?_) (h k)
  rintro x ⟨⟨n, rfl⟩, hx⟩
  refine ⟨⟨(n : ℤ), by simp⟩, ?_⟩
  have e1 : (2 : ℝ) ^ ((k : ℤ) + 1) = (2 : ℝ) ^ (k + 1) := by
    rw [← zpow_natCast]; push_cast; rfl
  have e2 : (2 : ℝ) ^ (k : ℤ) = (2 : ℝ) ^ k := zpow_natCast 2 k
  rw [e1, e2]
  exact hx

end OMA.P_mo_420694

theorem OMA.solution : type_of% @OMA.S_mo_420694.main :=
  OMA.P_mo_420694.intCase
