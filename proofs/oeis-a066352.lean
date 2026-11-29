import OMAStatements.S_oeis_a066352

open OMA.S_oeis_a066352

theorem a066352_step_le_of_mem (m p : ℕ) (hp : p ≤ m) (h : p = 1 ∨ p.Prime) :
    step m ≤ m - p := by
  unfold step
  have h1 : p ≤ ((Finset.range (m + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
  omega

theorem a066352_step_le_pred (m : ℕ) : step m ≤ m - 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    unfold step
    omega
  · exact a066352_step_le_of_mem m 1 h (Or.inl rfl)

theorem a066352_iter_le : ∀ k m : ℕ, step^[k] m ≤ m - k := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply]
    have h1 := ih (step m)
    have h2 := a066352_step_le_pred m
    omega

theorem a066352_iter_self (m : ℕ) : step^[m] m = 0 := by
  have h := a066352_iter_le m m
  omega

theorem a066352_D_le (m : ℕ) : termCount m ≤ m :=
  Nat.sInf_le (show step^[m] m = 0 from a066352_iter_self m)

theorem a066352_D_step (m : ℕ) : termCount m ≤ termCount (step m) + 1 := by
  have hmem : termCount (step m) ∈ {k : ℕ | step^[k] (step m) = 0} :=
    Nat.sInf_mem ⟨step m, a066352_iter_self (step m)⟩
  exact Nat.sInf_le (show step^[termCount (step m) + 1] m = 0 from by
    rw [Function.iterate_succ_apply]
    exact hmem)

theorem a066352_tower_lt : ∀ j : ℕ, j < tower j := by
  intro j
  induction j with
  | zero => simp [tower]
  | succ j ih =>
    have h : tower j < 2 ^ tower j := Nat.lt_two_pow_self
    show j + 1 < 2 ^ tower j
    omega

theorem a066352_tower_mono : Monotone tower :=
  monotone_nat_of_le_succ (fun j => (Nat.lt_two_pow_self (n := tower j)).le)

theorem a066352_cramer_step (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
      (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2)
    (m : ℕ) (hm : 2 ≤ m) : (step m : ℝ) ≤ C * (Real.log (m : ℝ)) ^ 2 := by
  have hp : (Nat.findGreatest Nat.Prime m).Prime :=
    Nat.findGreatest_spec (P := Nat.Prime) hm Nat.prime_two
  have hpm : Nat.findGreatest Nat.Prime m ≤ m := Nat.findGreatest_le m
  obtain ⟨p, hpdef⟩ : ∃ p, p = Nat.findGreatest Nat.Prime m := ⟨_, rfl⟩
  rw [← hpdef] at hp hpm
  have hq : ∃ q, m < q ∧ q.Prime := by
    obtain ⟨q0, hq0, hq0p⟩ := Nat.exists_infinite_primes (m + 1)
    exact ⟨q0, by omega, hq0p⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.find hq := ⟨_, rfl⟩
  have hqs : m < q ∧ q.Prime := by
    rw [hqdef]
    exact Nat.find_spec hq
  have hcons : ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r := by
    intro r hpr hrq hr
    by_cases hrm : r ≤ m
    · rw [hpdef] at hpr
      exact Nat.findGreatest_is_greatest hpr hrm hr
    · rw [hqdef] at hrq
      exact Nat.find_min hq hrq ⟨by omega, hr⟩
  have h := hC p q hp hqs.2 (by omega) hcons
  have hstep : step m + p ≤ m := by
    have := a066352_step_le_of_mem m p hpm (Or.inr hp)
    omega
  have hstepR : (step m : ℝ) + (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hstep
  have hmq : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqs.1.le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpmR : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpm
  have hlog : Real.log (p : ℝ) ^ 2 ≤ Real.log (m : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hp1) (Real.log_le_log (by linarith) hpmR) 2
  have := mul_le_mul_of_nonneg_left hlog hC0
  linarith

theorem a066352_step_small (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
      (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2)
    (t : ℕ) (ht : 9 * C ≤ (t : ℝ)) (m : ℕ) (hm : m ≤ (2 ^ t) ^ 3) : step m ≤ t ^ 3 := by
  by_cases h2 : 2 ≤ m
  · have h := a066352_cramer_step C hC0 hC m h2
    have hmR : (m : ℝ) ≤ ((2 : ℝ) ^ t) ^ 3 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hl1 := Real.log_le_log hm0 hmR
    rw [Real.log_pow, Real.log_pow] at hl1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hl3 : Real.log (m : ℝ) ≤ 3 * (t : ℝ) := by
      have : (t : ℝ) * Real.log 2 ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 ht0
      push_cast at hl1
      linarith
    have hl0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hsq : Real.log (m : ℝ) ^ 2 ≤ (3 * (t : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hl3 2
    have h4 : C * Real.log (m : ℝ) ^ 2 ≤ C * (3 * (t : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hC0
    have h5 : C * (3 * (t : ℝ)) ^ 2 ≤ (t : ℝ) ^ 3 := by
      have : 9 * C * (t : ℝ) ^ 2 ≤ (t : ℝ) * (t : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      nlinarith
    have h6 : (step m : ℝ) ≤ (t : ℝ) ^ 3 := by linarith
    exact_mod_cast h6
  · have := a066352_step_le_pred m
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a066352.main := by
  rintro ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h := hC 2 3 Nat.prime_two Nat.prime_three (by norm_num) (fun r h1 h2 => by omega)
    norm_num at h
    have hl : 0 < Real.log (2 : ℝ) ^ 2 := by
      have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      positivity
    by_contra hneg
    have : C * Real.log (2 : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le hl.le
    linarith
  obtain ⟨s, hs⟩ := exists_nat_ge (9 * C)
  have hTs : ∀ j : ℕ, 9 * C ≤ (tower (s + j) : ℝ) := by
    intro j
    have h1 : s ≤ tower (s + j) :=
      (a066352_tower_lt s).le.trans (a066352_tower_mono (Nat.le_add_right s j))
    have h2 : (s : ℝ) ≤ (tower (s + j) : ℝ) := by exact_mod_cast h1
    linarith
  -- the induction on the height of the tower
  have hind : ∀ j m : ℕ, m ≤ tower (s + j) ^ 3 → termCount m ≤ tower s ^ 3 + j := by
    intro j
    induction j with
    | zero =>
      intro m hm
      exact (a066352_D_le m).trans hm
    | succ j ih =>
      intro m hm
      have hm' : m ≤ (2 ^ tower (s + j)) ^ 3 := hm
      have h1 := a066352_step_small C hC0 hC (tower (s + j)) (hTs j) m hm'
      have h2 := ih (step m) h1
      have h3 := a066352_D_step m
      omega
  have hlogmem : ∀ n : ℕ, n ≤ tower (logStar n) := fun n =>
    Nat.sInf_mem (s := {k : ℕ | n ≤ tower k}) ⟨n, (a066352_tower_lt n).le⟩
  have hcube : ∀ x : ℕ, x ≤ x ^ 3 := fun x => by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      simp
    · exact Nat.le_self_pow (by norm_num) x
  have hmain : ∀ n : ℕ, termCount n ≤ tower s ^ 3 + logStar n := by
    intro n
    apply hind (logStar n) n
    exact ((hlogmem n).trans (a066352_tower_mono (Nat.le_add_left _ s))).trans (hcube _)
  have hlog1 : ∀ n : ℕ, 2 ≤ n → 1 ≤ logStar n := by
    intro n hn
    by_contra h
    have h0 : logStar n = 0 := by omega
    have := hlogmem n
    rw [h0] at this
    simp [tower] at this
    omega
  have hK : ∀ n : ℕ, 2 ≤ n → termCount n ≤ (tower s ^ 3 + 1) * logStar n := by
    intro n hn
    have h1 := hmain n
    have h2 := hlog1 n hn
    have h3 : tower s ^ 3 ≤ tower s ^ 3 * logStar n := Nat.le_mul_of_pos_right _ h2
    calc termCount n ≤ tower s ^ 3 + logStar n := h1
      _ ≤ tower s ^ 3 * logStar n + logStar n := by omega
      _ = (tower s ^ 3 + 1) * logStar n := by ring
  refine ⟨?_, tower s ^ 3 + 1, by omega, ?_⟩
  · refine Asymptotics.IsBigO.of_bound ((tower s ^ 3 + 1 : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast hK n hn
  · intro n hn hex
    have hmem : termCount (a n) = n :=
      Nat.sInf_mem (s := {m : ℕ | termCount m = n}) hex
    by_contra hlt
    have hle : a n ≤ tower (n / (tower s ^ 3 + 1) - 1) := not_lt.mp hlt
    have hpos : 0 < tower s ^ 3 :=
      pow_pos (lt_of_le_of_lt (Nat.zero_le s) (a066352_tower_lt s)) 3
    by_cases h2 : 2 ≤ a n
    · have h3 : logStar (a n) ≤ n / (tower s ^ 3 + 1) - 1 :=
        Nat.sInf_le (s := {k : ℕ | a n ≤ tower k}) hle
      have h4 := hK (a n) h2
      rw [hmem] at h4
      have h5 : (tower s ^ 3 + 1) * logStar (a n) ≤
          (tower s ^ 3 + 1) * (n / (tower s ^ 3 + 1) - 1) := Nat.mul_le_mul_left _ h3
      have h6 : 1 ≤ n / (tower s ^ 3 + 1) := (Nat.one_le_div_iff (by omega)).mpr hn
      have h7 : (tower s ^ 3 + 1) * (n / (tower s ^ 3 + 1)) ≤ n := Nat.mul_div_le n _
      have h8 : (tower s ^ 3 + 1) * (n / (tower s ^ 3 + 1) - 1) =
          (tower s ^ 3 + 1) * (n / (tower s ^ 3 + 1)) - (tower s ^ 3 + 1) := by
        rw [Nat.mul_sub, Nat.mul_one]
      omega
    · have h3 := a066352_D_le (a n)
      rw [hmem] at h3
      omega
