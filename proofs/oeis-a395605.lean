import OMAStatements.S_oeis_a395605

open OMA.S_oeis_a395605 Filter

theorem OMA.binet : ∀ n : ℕ, (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n
  | 0 => by norm_num [lucas]
  | 1 => by
    have h : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
    simp only [lucas, pow_one]
    push_cast
    linarith
  | n + 2 => by
    have h1 := OMA.binet (n + 1)
    have h2 := OMA.binet n
    have e1 := Real.goldenRatio_sq
    have e2 := Real.goldenConj_sq
    simp only [lucas]
    push_cast
    rw [h1, h2, pow_add Real.goldenRatio n 2, pow_add Real.goldenConj n 2, e1, e2]
    ring

theorem OMA.triple (m : ℕ) (hm : Odd m) :
    (lucas (3 * m) : ℤ) = (lucas m : ℤ) ^ 3 + 3 * (lucas m : ℤ) := by
  have h : ((lucas (3 * m) : ℤ) : ℝ) = (((lucas m : ℤ) ^ 3 + 3 * (lucas m : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [OMA.binet, OMA.binet]
    have hp : (Real.goldenRatio * Real.goldenConj) ^ m = -1 := by
      rw [Real.goldenRatio_mul_goldenConj]
      exact hm.neg_one_pow
    rw [mul_pow] at hp
    rw [mul_comm 3 m, pow_mul, pow_mul]
    linear_combination (-3 * (Real.goldenRatio ^ m + Real.goldenConj ^ m)) * hp
  exact_mod_cast h

theorem OMA.step (k : ℕ) :
    (lucas (3 ^ (k + 1)) : ℤ) = (lucas (3 ^ k) : ℤ) ^ 3 + 3 * (lucas (3 ^ k) : ℤ) := by
  rw [pow_succ, mul_comm]
  exact OMA.triple _ (Odd.pow (by decide))

theorem OMA.one_mod : ∀ k : ℕ, ∃ q : ℤ, (lucas (3 ^ k) : ℤ) = 3 * q + 1
  | 0 => ⟨0, by norm_num [lucas]⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := OMA.one_mod k
    refine ⟨9 * q ^ 3 + 9 * q ^ 2 + 6 * q + 1, ?_⟩
    rw [OMA.step, hq]
    ring

theorem OMA.ratio (k : ℕ) : ∃ h : ℤ, h % 3 = 2 ∧
    (lucas (3 ^ (k + 2)) : ℤ) - lucas (3 ^ (k + 1))
      = ((lucas (3 ^ (k + 1)) : ℤ) - lucas (3 ^ k)) * (3 * h) := by
  obtain ⟨q, hq⟩ := OMA.one_mod k
  obtain ⟨q', hq'⟩ := OMA.one_mod (k + 1)
  refine ⟨3 * (q' ^ 2 + q * q' + q ^ 2 + q' + q) + 2, by omega, ?_⟩
  have s0 := OMA.step k
  rw [OMA.step (k + 1), hq', hq]
  rw [hq', hq] at s0
  linear_combination (-1 : ℤ) * s0

theorem OMA.wseq : ∃ w : ℕ → ℤ,
    (∀ k, (lucas (3 ^ (k + 1)) : ℤ) - lucas (3 ^ k) = 3 ^ (k + 1) * w k) ∧
    ∀ k, ¬ (3 : ℤ) ∣ w (k + 1) - w k := by
  choose h hh1 hh2 using OMA.ratio
  obtain ⟨w, hw0, hws⟩ : ∃ w : ℕ → ℤ, w 0 = 1 ∧ ∀ k, w (k + 1) = h k * w k :=
    ⟨fun k => Nat.rec 1 (fun k wk => h k * wk) k, rfl, fun k => rfl⟩
  have hmod : ∀ k, w k % 3 = 1 ∨ w k % 3 = 2 := by
    intro k
    induction k with
    | zero => left; rw [hw0]; norm_num
    | succ k ih =>
      rw [hws, Int.mul_emod, hh1]
      rcases ih with ih | ih <;> rw [ih] <;> norm_num
  refine ⟨w, ?_, ?_⟩
  · intro k
    induction k with
    | zero => rw [hw0]; norm_num [lucas]
    | succ k ih =>
      rw [hh2 k, ih, hws]
      ring
  · intro k hdiv
    have e : w (k + 1) - w k = (h k - 1) * w k := by rw [hws]; ring
    rw [e] at hdiv
    have h1 : ((h k - 1) * w k) % 3 = 0 := Int.emod_eq_zero_of_dvd hdiv
    rw [Int.mul_emod, Int.sub_emod, hh1 k] at h1
    rcases hmod k with ih | ih <;> rw [ih] at h1 <;> norm_num at h1

theorem OMA.Bpow (k : ℕ) : B (3 ^ (k + 1)) = (lucas (3 ^ (k + 1)) : ℤ) - lucas (3 ^ k) := by
  unfold B
  rw [Nat.sum_divisors_prime_pow Nat.prime_three, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ j ∈ Finset.range k, ArithmeticFunction.moebius (3 ^ (j + 1 + 1))
      * (lucas (3 ^ (k + 1) / 3 ^ (j + 1 + 1)) : ℤ) = 0 := by
    intro j _
    rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three (by omega),
      if_neg (by omega), zero_mul]
  rw [Finset.sum_eq_zero h0]
  have e1 : 3 ^ (k + 1) / 3 ^ (0 + 1) = 3 ^ k := by
    rw [zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [e1]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a395605.main := by
  intro H
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz, -⟩ := H 2 3 (by norm_num) (by simpa using Nat.nth_prime_one_eq_three.symm)
    (by norm_num) (by norm_num)
  obtain ⟨w, hw1, hw2⟩ := OMA.wseq
  have hs : Tendsto (fun k : ℕ => (w k : ℚ_[3])) atTop (nhds (z : ℚ_[3])) := by
    have h1 := hz.comp (tendsto_add_atTop_nat 1)
    refine h1.congr (fun k => ?_)
    simp only [Function.comp_apply]
    rw [OMA.Bpow, hw1]
    push_cast
    field_simp
  have hd := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  rw [sub_self] at hd
  obtain ⟨k, hk⟩ := (hd.eventually (Metric.ball_mem_nhds 0 one_pos)).exists
  rw [dist_zero_right] at hk
  simp only [Function.comp_apply] at hk
  have hk' : ‖((w (k + 1) - w k : ℤ) : ℚ_[3])‖ < 1 := by
    push_cast
    exact hk
  exact hw2 k (by exact_mod_cast Padic.norm_intCast_lt_one_iff.1 hk')
