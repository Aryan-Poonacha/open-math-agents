import OMAStatements.S_oeis_a388269

namespace OMA.P_oeis_a388269

/-- If `q = s / k` and `s` divides `k * t` with `t > 0`, then the numerator of `q` is at most `t`. -/
theorem num_le (s k t : ℕ) (hk : 0 < k) (ht : 0 < t) (hdvd : s ∣ k * t) (q : ℚ)
    (hq : q = (s : ℚ) / (k : ℚ)) : q.num ≤ (t : ℤ) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : q * q.den = q.num := Rat.mul_den_eq_num q
  have h2 : (s : ℚ) * q.den = q.num * k := by
    rw [← h1, hq]
    field_simp
  have h3 : (s : ℤ) * q.den = q.num * k := by exact_mod_cast h2
  obtain ⟨c, hc⟩ := hdvd
  have hc' : (k : ℤ) * (t : ℤ) = (s : ℤ) * c := by exact_mod_cast hc
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have h4 : q.num * (c : ℤ) = (t : ℤ) * q.den := by
    apply mul_left_cancel₀ hkz
    linear_combination (-(c : ℤ)) * h3 - (q.den : ℤ) * hc'
  have h5 : q.num.natAbs ∣ t * q.den := by
    have h : q.num ∣ (t : ℤ) * q.den := ⟨c, h4.symm⟩
    have h' := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using h'
  have h6 : q.num.natAbs ∣ t := (Rat.reduced q).dvd_of_dvd_mul_right h5
  have h7 : (q.num.natAbs : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.le_of_dvd ht h6
  exact le_trans Int.le_natAbs h7

end OMA.P_oeis_a388269

open OMA.P_oeis_a388269 OMA.S_oeis_a388269 in
theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  constructor
  · rintro k ⟨hk, hdvd⟩ hodd
    refine ⟨hodd, ?_⟩
    have hpos : 0 < (Nat.divisors k).card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩
    exact num_le _ k _ hk hpos hdvd _ rfl
  · rintro k ⟨hk, m, hm⟩ hodd
    refine ⟨hodd, ?_⟩
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hq : ((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ) = (m : ℚ) := by
      rw [hm]
      push_cast
      field_simp
    have hle : ArithmeticFunction.sigma 1 k ≤ (Nat.divisors k).card * k := by
      rw [ArithmeticFunction.sigma_one_apply]
      have h := Finset.sum_le_card_nsmul (Nat.divisors k) (fun d => d) k
        (fun d hd => Nat.divisor_le hd)
      simpa [smul_eq_mul] using h
    rw [hm] at hle
    have hmt : m ≤ (Nat.divisors k).card :=
      Nat.le_of_mul_le_mul_left (by rw [mul_comm k (Nat.divisors k).card]; exact hle) hk
    show ((Nat.divisors k).card : ℤ) ≥ (((ArithmeticFunction.sigma 1 k : ℕ) : ℚ) / (k : ℚ)).num
    rw [hq, Rat.num_natCast]
    exact_mod_cast hmt
