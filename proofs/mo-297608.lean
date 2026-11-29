import OMAStatements.S_mo_297608

open Finset

/-- Coefficients of the numerator polynomial `B_i` with
`∑_m binom(p+q+m, p+q) (m+p)^i X^m = B_i(X) / (1-X)^(p+q+i+1)`. -/
def mo297608_A (p q : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => (p : ℤ) * mo297608_A p q i 0
  | i + 1, j + 1 =>
      ((p : ℤ) + j + 1) * mo297608_A p q i (j + 1) + ((q : ℤ) + i + 1 - j) * mo297608_A p q i j

theorem mo297608_A_zero (p q : ℕ) : ∀ i j : ℕ, i < j → mo297608_A p q i j = 0 := by
  intro i
  induction i with
  | zero =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [mo297608_A]
  | succ i ih =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [mo297608_A, ih (j + 1) (by omega), ih j (by omega)]

theorem mo297608_A_nonneg (p q : ℕ) : ∀ i j : ℕ, 0 ≤ mo297608_A p q i j := by
  intro i
  induction i with
  | zero =>
    intro j
    cases j <;> simp [mo297608_A]
  | succ i ih =>
    intro j
    cases j with
    | zero =>
      simp only [mo297608_A]
      exact mul_nonneg (by positivity) (ih 0)
    | succ j =>
      simp only [mo297608_A]
      by_cases h : j ≤ i
      · have hc : (j : ℤ) ≤ i := by exact_mod_cast h
        exact add_nonneg (mul_nonneg (by positivity) (ih _))
          (mul_nonneg (by linarith [Int.natCast_nonneg q]) (ih _))
      · rw [mo297608_A_zero p q i j (by omega), mo297608_A_zero p q i (j + 1) (by omega)]
        simp

theorem mo297608_A_sum_succ (p q i : ℕ) :
    ∑ j ∈ range (i + 2), mo297608_A p q (i + 1) j =
      ((p : ℤ) + q + i + 1) * ∑ j ∈ range (i + 1), mo297608_A p q i j := by
  have h1 : ∑ j ∈ range (i + 2), ((p : ℤ) + j) * mo297608_A p q i j =
      ∑ j ∈ range (i + 1), ((p : ℤ) + j + 1) * mo297608_A p q i (j + 1) +
        (p : ℤ) * mo297608_A p q i 0 := by
    rw [sum_range_succ']
    simp [add_assoc]
  have h2 : ∑ j ∈ range (i + 2), ((p : ℤ) + j) * mo297608_A p q i j =
      ∑ j ∈ range (i + 1), ((p : ℤ) + j) * mo297608_A p q i j := by
    rw [sum_range_succ, mo297608_A_zero p q i (i + 1) (by omega)]
    simp
  have h3 : ∑ j ∈ range (i + 1), ((q : ℤ) + i + 1 - j) * mo297608_A p q i j +
      ∑ j ∈ range (i + 1), ((p : ℤ) + j) * mo297608_A p q i j =
      ((p : ℤ) + q + i + 1) * ∑ j ∈ range (i + 1), mo297608_A p q i j := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [sum_range_succ']
  simp only [mo297608_A]
  rw [sum_add_distrib]
  linarith

theorem mo297608_A_sum_le (p q : ℕ) :
    ∀ i : ℕ, ∑ j ∈ range (i + 1), mo297608_A p q i j ≤ ((p + q + i).factorial : ℤ) := by
  intro i
  induction i with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, mo297608_A, add_zero]
    exact_mod_cast Nat.factorial_pos _
  | succ i ih =>
    rw [mo297608_A_sum_succ]
    have e : p + q + (i + 1) = (p + q + i) + 1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    have hpos : (0 : ℤ) ≤ (p : ℤ) + q + i + 1 := by positivity
    have := mul_le_mul_of_nonneg_left ih hpos
    linarith

/-- A Worpitzky-type identity for the numerators. -/
theorem mo297608_W (p q : ℕ) : ∀ i m : ℕ,
    ∑ j ∈ range (m + 1), mo297608_A p q i j * ((p + q + i + (m - j)).choose (p + q + i) : ℤ) =
      ((p + q + m).choose (p + q) : ℤ) * ((m : ℤ) + p) ^ i := by
  intro i
  induction i with
  | zero =>
    intro m
    rw [sum_range_succ']
    simp [mo297608_A]
  | succ i ih =>
    intro m
    rw [pow_succ, ← mul_assoc, ← ih m, sum_mul]
    have hf : ∑ j ∈ range (m + 1),
          ((p : ℤ) + j) * mo297608_A p q i j *
            ((p + q + (i + 1) + (m - j)).choose (p + q + (i + 1)) : ℤ) =
        ∑ j ∈ range m, ((p : ℤ) + j + 1) * mo297608_A p q i (j + 1) *
            ((p + q + (i + 1) + (m - (j + 1))).choose (p + q + (i + 1)) : ℤ) +
          (p : ℤ) * mo297608_A p q i 0 *
            ((p + q + (i + 1) + m).choose (p + q + (i + 1)) : ℤ) := by
      rw [sum_range_succ']
      simp [add_assoc]
    have hg : ∑ j ∈ range (m + 1),
          ((q : ℤ) + i + 1 - j) * mo297608_A p q i j *
            ((p + q + i + (m - j)).choose (p + q + i + 1) : ℤ) =
        ∑ j ∈ range m, ((q : ℤ) + i + 1 - j) * mo297608_A p q i j *
            ((p + q + (i + 1) + (m - (j + 1))).choose (p + q + (i + 1)) : ℤ) := by
      rw [sum_range_succ]
      have z : (p + q + i + (m - m)).choose (p + q + i + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [z]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      refine sum_congr rfl (fun j hj => ?_)
      have hj' : j < m := mem_range.mp hj
      have e : p + q + (i + 1) + (m - (j + 1)) = p + q + i + (m - j) := by omega
      rw [e]
      rfl
    have hfg : ∑ j ∈ range (m + 1),
          ((p : ℤ) + j) * mo297608_A p q i j *
            ((p + q + (i + 1) + (m - j)).choose (p + q + (i + 1)) : ℤ) +
        ∑ j ∈ range (m + 1),
          ((q : ℤ) + i + 1 - j) * mo297608_A p q i j *
            ((p + q + i + (m - j)).choose (p + q + i + 1) : ℤ) =
        ∑ j ∈ range (m + 1), mo297608_A p q i j *
          ((p + q + i + (m - j)).choose (p + q + i) : ℤ) * ((m : ℤ) + p) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun j hj => ?_)
      have hjm : j ≤ m := by
        have := mem_range.mp hj
        omega
      have c1 : ((p + q + (i + 1) + (m - j)).choose (p + q + (i + 1)) : ℤ) =
          ((p + q + i + (m - j)).choose (p + q + i) : ℤ) +
            ((p + q + i + (m - j)).choose (p + q + i + 1) : ℤ) := by
        have e : p + q + (i + 1) + (m - j) = (p + q + i + (m - j)) + 1 := by omega
        have e' : p + q + (i + 1) = (p + q + i) + 1 := by omega
        rw [e, e', Nat.choose_succ_succ]
        push_cast
        ring
      have c2 : ((p + q + i + (m - j)).choose (p + q + i + 1) : ℤ) * ((p : ℤ) + q + i + 1) =
          ((p + q + i + (m - j)).choose (p + q + i) : ℤ) * ((m : ℤ) - j) := by
        have h := Nat.choose_succ_right_eq (p + q + i + (m - j)) (p + q + i)
        have e : p + q + i + (m - j) - (p + q + i) = m - j := by omega
        rw [e] at h
        have h' := congrArg (Nat.cast : ℕ → ℤ) h
        push_cast [Nat.cast_sub hjm] at h'
        linarith
      linear_combination ((p : ℤ) + j) * mo297608_A p q i j * c1 + mo297608_A p q i j * c2
    rw [← hfg, hf, hg, sum_range_succ']
    simp only [mo297608_A, Nat.sub_zero]
    have hsplit : ∑ k ∈ range m,
          (((p : ℤ) + k + 1) * mo297608_A p q i (k + 1) +
            ((q : ℤ) + i + 1 - k) * mo297608_A p q i k) *
          ((p + q + (i + 1) + (m - (k + 1))).choose (p + q + (i + 1)) : ℤ) =
        ∑ j ∈ range m, ((p : ℤ) + j + 1) * mo297608_A p q i (j + 1) *
            ((p + q + (i + 1) + (m - (j + 1))).choose (p + q + (i + 1)) : ℤ) +
        ∑ j ∈ range m, ((q : ℤ) + i + 1 - j) * mo297608_A p q i j *
            ((p + q + (i + 1) + (m - (j + 1))).choose (p + q + (i + 1)) : ℤ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun j _ => add_mul _ _ _)
    rw [hsplit]
    ring

theorem mo297608_pascal : ∀ N : ℕ,
    PowerSeries.mk (fun k => (-1 : ℤ) ^ k * (N.choose k : ℤ)) = (1 - PowerSeries.X) ^ N := by
  intro N
  induction N with
  | zero =>
    ext k
    cases k <;> simp [PowerSeries.coeff_one]
  | succ N ih =>
    rw [pow_succ, ← ih]
    ext k
    cases k with
    | zero => simp [mul_sub]
    | succ k =>
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]
      simp only [PowerSeries.coeff_mk]
      rw [Nat.choose_succ_succ]
      push_cast
      ring

/-- The inner sum of the question in closed form. -/
theorem mo297608_inner (p q i l : ℕ) :
    ∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) * ((p + q + i + 2).choose k : ℤ) *
        ((p + q + (l - k) + 1).choose (p + q) : ℤ) * ((p + 1 + (l - k) : ℕ) : ℤ) ^ i =
      -(mo297608_A p q i (l + 1) - mo297608_A p q i l) +
        (-1 : ℤ) ^ (l + 1) * ((p + q + i + 2).choose (l + 1) : ℤ) * (p : ℤ) ^ i := by
  have hH : (PowerSeries.mk fun m => ((p + q + i + m).choose (p + q + i) : ℤ)) *
      (1 - PowerSeries.X) ^ (p + q + i + 1) = 1 := by
    have h := PowerSeries.mk_one_pow_eq_mk_choose_add ℤ (p + q + i)
    have h2 : (PowerSeries.mk fun m => ((p + q + i + m).choose (p + q + i) : ℤ)) =
        PowerSeries.mk fun m => (((p + q + i + m).choose (p + q + i) : ℕ) : ℤ) := rfl
    rw [h2, ← h, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  have hG : (PowerSeries.mk fun m => ((p + q + m).choose (p + q) : ℤ) * ((m : ℤ) + p) ^ i) =
      PowerSeries.mk (mo297608_A p q i) *
        PowerSeries.mk fun m => ((p + q + i + m).choose (p + q + i) : ℤ) := by
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    simp only [PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => mo297608_A p q i a * ((p + q + i + b).choose (p + q + i) : ℤ)) m]
    exact (mo297608_W p q i m).symm
  have key : PowerSeries.mk (fun k => (-1 : ℤ) ^ k * ((p + q + i + 2).choose k : ℤ)) *
      (PowerSeries.mk fun m => ((p + q + m).choose (p + q) : ℤ) * ((m : ℤ) + p) ^ i) =
      (1 - PowerSeries.X) * PowerSeries.mk (mo297608_A p q i) := by
    rw [mo297608_pascal, hG]
    have e : p + q + i + 2 = (p + q + i + 1) + 1 := by omega
    rw [e, pow_succ]
    calc (1 - PowerSeries.X) ^ (p + q + i + 1) * (1 - PowerSeries.X) *
          (PowerSeries.mk (mo297608_A p q i) *
            PowerSeries.mk fun m => ((p + q + i + m).choose (p + q + i) : ℤ))
        = (1 - PowerSeries.X) * PowerSeries.mk (mo297608_A p q i) *
          ((PowerSeries.mk fun m => ((p + q + i + m).choose (p + q + i) : ℤ)) *
            (1 - PowerSeries.X) ^ (p + q + i + 1)) := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.mk (mo297608_A p q i) := by rw [hH, mul_one]
  have hc := congrArg (PowerSeries.coeff (l + 1)) key
  rw [PowerSeries.coeff_mul, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hc
  simp only [PowerSeries.coeff_mk] at hc
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (-1 : ℤ) ^ a * ((p + q + i + 2).choose a : ℤ) *
      (((p + q + b).choose (p + q) : ℤ) * ((b : ℤ) + p) ^ i)) (l + 1), sum_range_succ] at hc
  have hs : ∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) * ((p + q + i + 2).choose k : ℤ) *
        ((p + q + (l - k) + 1).choose (p + q) : ℤ) * ((p + 1 + (l - k) : ℕ) : ℤ) ^ i =
      -∑ k ∈ range (l + 1), (-1 : ℤ) ^ k * ((p + q + i + 2).choose k : ℤ) *
        (((p + q + (l + 1 - k)).choose (p + q) : ℤ) * (((l + 1 - k : ℕ) : ℤ) + p) ^ i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ l := by
      have := mem_range.mp hk
      omega
    have e : l + 1 - k = (l - k) + 1 := by omega
    rw [e]
    push_cast
    have e2 : p + q + (l - k + 1) = p + q + (l - k) + 1 := by omega
    rw [e2]
    ring
  rw [hs]
  simp only [Nat.sub_self, Nat.cast_zero, zero_add, add_zero, Nat.choose_self, Nat.cast_one,
    one_mul] at hc
  linarith

theorem mo297608_abs (a b c : ℤ) (s : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : s = 1 ∨ s = -1) : |-(a - b) + s * c| ≤ a + b + c := by
  rw [abs_le]
  rcases hs with h | h <;> subst h <;> constructor <;> linarith

/-- Integer bound on the sum of absolute values of the inner sums. -/
theorem mo297608_bound (p q i : ℕ) :
    ∑ l ∈ range i, |∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) * ((p + q + i + 2).choose k : ℤ) *
        ((p + q + (l - k) + 1).choose (p + q) : ℤ) * ((p + 1 + (l - k) : ℕ) : ℤ) ^ i| ≤
      2 * ((p + q + i).factorial : ℤ) + (p : ℤ) ^ i * 2 ^ (p + q + i + 2) := by
  have hterm : ∀ l ∈ range i,
      |∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) * ((p + q + i + 2).choose k : ℤ) *
        ((p + q + (l - k) + 1).choose (p + q) : ℤ) * ((p + 1 + (l - k) : ℕ) : ℤ) ^ i| ≤
      mo297608_A p q i (l + 1) + mo297608_A p q i l +
        ((p + q + i + 2).choose (l + 1) : ℤ) * (p : ℤ) ^ i := by
    intro l _
    rw [mo297608_inner, mul_assoc]
    exact mo297608_abs _ _ _ _ (mo297608_A_nonneg p q i _) (mo297608_A_nonneg p q i _)
      (by positivity) (neg_one_pow_eq_or ℤ (l + 1))
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul]
  have hT := mo297608_A_sum_le p q i
  have h1 : ∑ l ∈ range i, mo297608_A p q i (l + 1) ≤ ∑ j ∈ range (i + 1), mo297608_A p q i j := by
    rw [sum_range_succ']
    linarith [mo297608_A_nonneg p q i 0]
  have h2 : ∑ l ∈ range i, mo297608_A p q i l ≤ ∑ j ∈ range (i + 1), mo297608_A p q i j := by
    rw [sum_range_succ]
    linarith [mo297608_A_nonneg p q i i]
  have h3 : ∑ l ∈ range i, ((p + q + i + 2).choose (l + 1) : ℤ) ≤ 2 ^ (p + q + i + 2) := by
    have hn : ∑ l ∈ range i, (p + q + i + 2).choose (l + 1) ≤ 2 ^ (p + q + i + 2) := by
      rw [← Nat.sum_range_choose (p + q + i + 2), sum_range_succ']
      refine le_trans (sum_le_sum_of_subset ?_) (Nat.le_add_right _ _)
      exact range_subset_range.mpr (by omega)
    exact_mod_cast hn
  have h4 : (∑ l ∈ range i, ((p + q + i + 2).choose (l + 1) : ℤ)) * (p : ℤ) ^ i ≤
      (p : ℤ) ^ i * 2 ^ (p + q + i + 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_297608.main := by
  intro p q
  have hlim : Filter.Tendsto
      (fun i : ℕ => 2 * (1 / ((i : ℝ) + 1)) +
        (2 : ℝ) ^ (p + q + 2) * ((2 * (p : ℝ)) ^ i / (i.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have h2 := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (p : ℝ))).const_mul
      ((2 : ℝ) ^ (p + q + 2))
    simpa using h1.add h2
  refine squeeze_zero (fun i => sum_nonneg (fun l _ => abs_nonneg _)) (fun i => ?_) hlim
  have hF : (0 : ℝ) < ((p + q + i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcast : ∑ l ∈ range i,
        |∑ k ∈ range (l + 1), (-1 : ℝ) ^ (k + 1) * ((p + q + i + 2).choose k : ℝ) *
          ((p + q + (l - k) + 1).choose (p + q) : ℝ) * ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
          ((p + q + i + 1).factorial : ℝ)| =
      ((∑ l ∈ range i, |∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) *
          ((p + q + i + 2).choose k : ℤ) * ((p + q + (l - k) + 1).choose (p + q) : ℤ) *
          ((p + 1 + (l - k) : ℕ) : ℤ) ^ i| : ℤ) : ℝ) / ((p + q + i + 1).factorial : ℝ) := by
    push_cast
    rw [sum_div]
    refine sum_congr rfl (fun l _ => ?_)
    rw [← sum_div, abs_div, abs_of_pos hF]
  rw [hcast]
  have hb : ((∑ l ∈ range i, |∑ k ∈ range (l + 1), (-1 : ℤ) ^ (k + 1) *
          ((p + q + i + 2).choose k : ℤ) * ((p + q + (l - k) + 1).choose (p + q) : ℤ) *
          ((p + 1 + (l - k) : ℕ) : ℤ) ^ i| : ℤ) : ℝ) ≤
      2 * ((p + q + i).factorial : ℝ) + (p : ℝ) ^ i * 2 ^ (p + q + i + 2) := by
    exact_mod_cast mo297608_bound p q i
  have hfs : ((p + q + i + 1).factorial : ℝ) = ((p : ℝ) + q + i + 1) * ((p + q + i).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hF0 : (0 : ℝ) < ((p + q + i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hI0 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hIF : (i.factorial : ℝ) ≤ ((p + q + i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have ht1 : 2 * ((p + q + i).factorial : ℝ) / ((p + q + i + 1).factorial : ℝ) ≤
      2 * (1 / ((i : ℝ) + 1)) := by
    rw [hfs, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpq : (0 : ℝ) ≤ (p : ℝ) + q := by positivity
    nlinarith
  have ht2 : (p : ℝ) ^ i * 2 ^ (p + q + i + 2) / ((p + q + i + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (p + q + 2) * ((2 * (p : ℝ)) ^ i / (i.factorial : ℝ)) := by
    have e : (p : ℝ) ^ i * 2 ^ (p + q + i + 2) = (2 : ℝ) ^ (p + q + 2) * (2 * (p : ℝ)) ^ i := by
      rw [mul_pow]
      have : p + q + i + 2 = (p + q + 2) + i := by omega
      rw [this, pow_add]
      ring
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hI0 hIF
  calc _ ≤ (2 * ((p + q + i).factorial : ℝ) + (p : ℝ) ^ i * 2 ^ (p + q + i + 2)) /
        ((p + q + i + 1).factorial : ℝ) := div_le_div_of_nonneg_right hb hF.le
    _ = 2 * ((p + q + i).factorial : ℝ) / ((p + q + i + 1).factorial : ℝ) +
        (p : ℝ) ^ i * 2 ^ (p + q + i + 2) / ((p + q + i + 1).factorial : ℝ) := add_div _ _ _
    _ ≤ _ := add_le_add ht1 ht2
