import OMAStatements.S_mo_423128

open Finset

universe u

/-- Shannon entropy. -/
noncomputable def mo4_H {E : Type u} [Fintype E] (p : E → ℝ) : ℝ := ∑ x, Real.negMulLog (p x)

/-- Centred information of a letter. -/
noncomputable def mo4_d {E : Type u} [Fintype E] (p : E → ℝ) (x : E) : ℝ :=
  -Real.log (p x) - mo4_H p

/-- Variance of the information. -/
noncomputable def mo4_V {E : Type u} [Fintype E] (p : E → ℝ) : ℝ := ∑ x, p x * mo4_d p x ^ 2

/-- Centred information of a word. -/
noncomputable def mo4_T {E : Type u} [Fintype E] (p : E → ℝ) {n : ℕ} (w : Fin n → E) : ℝ :=
  ∑ i, mo4_d p (w i)

theorem mo4_mass {E : Type u} [Fintype E] (p : E → ℝ) (hsum : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Fin n → E, ∏ i, p (w i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : E) => p x)]
  simp [hsum]

theorem mo4_mean {E : Type u} [Fintype E] (p : E → ℝ) (hsum : ∑ x, p x = 1) :
    ∑ x, p x * mo4_d p x = 0 := by
  have h : ∑ x, p x * mo4_d p x = (∑ x, Real.negMulLog (p x)) - (∑ x, p x) * mo4_H p := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    simp only [mo4_d, Real.negMulLog]
    ring
  rw [h, hsum]
  simp [mo4_H]

theorem mo4_pair {E : Type u} [Fintype E] (p : E → ℝ) (hsum : ∑ x, p x = 1) (n : ℕ)
    (i j : Fin n) :
    ∑ w : Fin n → E, (∏ k, p (w k)) * (mo4_d p (w i) * mo4_d p (w j)) =
      if i = j then mo4_V p else 0 := by
  have key : ∀ w : Fin n → E, (∏ k, p (w k)) * (mo4_d p (w i) * mo4_d p (w j)) =
      ∏ k, (p (w k) * ((if k = i then mo4_d p (w k) else 1) *
        (if k = j then mo4_d p (w k) else 1))) := by
    intro w
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ i (fun k => mo4_d p (w k)),
      prod_ite_eq' univ j (fun k => mo4_d p (w k))]
    simp
  rw [Finset.sum_congr rfl (fun w _ => key w)]
  rw [← Fintype.prod_sum (fun (k : Fin n) (x : E) =>
    p x * ((if k = i then mo4_d p x else 1) * (if k = j then mo4_d p x else 1)))]
  split_ifs with hij
  · subst hij
    rw [prod_eq_single i]
    · simp only [if_true, mo4_V]
      exact sum_congr rfl (fun x _ => by ring)
    · intro b _ hb
      simp [hb, hsum]
    · intro h
      exact absurd (mem_univ i) h
  · apply prod_eq_zero (mem_univ i)
    simp only [if_true, if_neg hij, mul_one]
    exact mo4_mean p hsum

theorem mo4_second {E : Type u} [Fintype E] (p : E → ℝ) (hsum : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Fin n → E, (∏ k, p (w k)) * (mo4_T p w) ^ 2 = n * mo4_V p := by
  have e : ∀ w : Fin n → E, (∏ k, p (w k)) * (mo4_T p w) ^ 2 =
      ∑ i, ∑ j, (∏ k, p (w k)) * (mo4_d p (w i) * mo4_d p (w j)) := by
    intro w
    rw [sq, mo4_T, Finset.sum_mul_sum, Finset.mul_sum]
    exact sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
  rw [sum_congr rfl (fun w _ => e w), sum_comm]
  have h : ∀ i : Fin n,
      ∑ w : Fin n → E, ∑ j, (∏ k, p (w k)) * (mo4_d p (w i) * mo4_d p (w j)) = mo4_V p := by
    intro i
    rw [sum_comm]
    simp [mo4_pair p hsum n i]
  rw [sum_congr rfl (fun i _ => h i)]
  simp

theorem mo4_cheb {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ w ∈ univ.filter (fun w : Fin n → E => t < |mo4_T p w|), ∏ k, p (w k)) * t ^ 2 ≤
      n * mo4_V p := by
  rw [← mo4_second p hsum n, Finset.sum_mul]
  refine le_trans (sum_le_sum (fun w hw => ?_))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => ?_))
  · have hw' := (mem_filter.mp hw).2
    have h2 : t ^ 2 ≤ (mo4_T p w) ^ 2 := by
      rw [← sq_abs (mo4_T p w)]
      exact pow_le_pow_left₀ ht.le hw'.le 2
    exact mul_le_mul_of_nonneg_left h2 (prod_nonneg (fun k _ => hp _))
  · exact mul_nonneg (prod_nonneg (fun k _ => hp _)) (sq_nonneg _)

theorem mo4_weight {E : Type u} [Fintype E] (p : E → ℝ) (n : ℕ) (w : Fin n → E)
    (hw : 0 < ∏ k, p (w k)) :
    ∏ k, p (w k) = Real.exp (-(n * mo4_H p + mo4_T p w)) := by
  have hne : ∀ k ∈ (univ : Finset (Fin n)), p (w k) ≠ 0 := by
    intro k _ h0
    rw [prod_eq_zero (mem_univ k) h0] at hw
    exact lt_irrefl _ hw
  have hlog : Real.log (∏ k, p (w k)) = -(n * mo4_H p + mo4_T p w) := by
    rw [Real.log_prod hne, mo4_T]
    simp only [mo4_d]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp
  rw [← hlog, Real.exp_log hw]

theorem mo4_bounds {E : Type u} [Fintype E] (p : E → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hsum : ∑ x, p x = 1) (ε δ : ℝ) (hε0 : 0 < ε) (hδ : 0 < δ) (n : ℕ)
    (hn : 0 < n) (hb : mo4_V p ≤ min ε ((1 - ε) / 2) * (n * δ ^ 2)) :
    ((OMA.S_mo_423128.coverSize p ε n : ℕ) : ℝ) ≤ Real.exp (n * (mo4_H p + δ)) ∧
      (1 - ε) / 2 * Real.exp (n * (mo4_H p - δ)) ≤
        ((OMA.S_mo_423128.coverSize p ε n : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht : (0 : ℝ) < n * δ := by positivity
  have hq0 : ∀ w : Fin n → E, 0 ≤ ∏ k, p (w k) := fun w => prod_nonneg (fun k _ => hp _)
  -- the mass of the bad words
  have hβ : (∑ w ∈ univ.filter (fun w : Fin n → E => n * δ < |mo4_T p w|), ∏ k, p (w k)) ≤
      min ε ((1 - ε) / 2) := by
    have h := mo4_cheb p hp hsum n (n * δ) ht
    have h2 : (n : ℝ) * mo4_V p ≤ min ε ((1 - ε) / 2) * (n * δ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hb hnR.le
      nlinarith
    exact le_of_mul_le_mul_right (h.trans h2) (by positivity)
  have hGc : (∑ w ∈ univ.filter (fun w : Fin n → E =>
      ¬ (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)), ∏ k, p (w k)) ≤
      ∑ w ∈ univ.filter (fun w : Fin n → E => n * δ < |mo4_T p w|), ∏ k, p (w k) := by
    rw [sum_filter, sum_filter]
    refine sum_le_sum (fun w _ => ?_)
    by_cases hG : (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)
    · rw [if_neg (not_not.mpr hG)]
      split_ifs
      · exact hq0 w
      · exact le_rfl
    · rw [if_pos hG]
      by_cases hbad : n * δ < |mo4_T p w|
      · rw [if_pos hbad]
      · rw [if_neg hbad]
        have hz : ¬ (0 < ∏ k, p (w k)) := fun hpos => hG ⟨hpos, not_lt.mp hbad⟩
        exact not_lt.mp hz
  have hlow : ∀ w : Fin n → E, (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ) →
      Real.exp (-(n * (mo4_H p + δ))) ≤ ∏ k, p (w k) := by
    intro w hw
    rw [mo4_weight p n w hw.1]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (mo4_T p w), hw.2])
  have hupp : ∀ w : Fin n → E, (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ) →
      ∏ k, p (w k) ≤ Real.exp (-(n * (mo4_H p - δ))) := by
    intro w hw
    rw [mo4_weight p n w hw.1]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (mo4_T p w), hw.2])
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin n → E))
    (fun w : Fin n → E => 0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ) (fun w => ∏ k, p (w k))
  rw [mo4_mass p hsum n] at hsplit
  have hS : OMA.S_mo_423128.coverSize p ε n =
      sInf {k : ℕ | ∃ A : Finset (Fin n → E),
        A.card = k ∧ 1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)} := rfl
  constructor
  · -- upper bound
    have hmem : (univ.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)).card ∈
        {k : ℕ | ∃ A : Finset (Fin n → E),
          A.card = k ∧ 1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)} :=
      ⟨_, rfl, by linarith [min_le_left ε ((1 - ε) / 2)]⟩
    have hle : OMA.S_mo_423128.coverSize p ε n ≤ (univ.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)).card := by
      rw [hS]
      exact Nat.sInf_le hmem
    have hcard := card_nsmul_le_sum (univ.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)) (fun w => ∏ k, p (w k))
        (Real.exp (-(n * (mo4_H p + δ)))) (fun w hw => hlow w (mem_filter.mp hw).2)
    rw [nsmul_eq_mul] at hcard
    have hG1 : (∑ w ∈ univ.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ), ∏ k, p (w k)) ≤ 1 := by
      have h0 : 0 ≤ ∑ w ∈ univ.filter (fun w : Fin n → E =>
          ¬ (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)), ∏ k, p (w k) :=
        sum_nonneg (fun w _ => hq0 w)
      linarith
    have hexp : Real.exp (-(n * (mo4_H p + δ))) * Real.exp (n * (mo4_H p + δ)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hcast : ((OMA.S_mo_423128.coverSize p ε n : ℕ) : ℝ) ≤
        ((univ.filter (fun w : Fin n → E =>
          0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)).card : ℝ) := by exact_mod_cast hle
    refine hcast.trans ?_
    have hpos := Real.exp_pos (n * (mo4_H p + δ))
    have h3 := mul_le_mul_of_nonneg_right (hcard.trans hG1) hpos.le
    rw [mul_assoc, hexp, mul_one, one_mul] at h3
    exact h3
  · -- lower bound
    have hne : {k : ℕ | ∃ A : Finset (Fin n → E),
        A.card = k ∧ 1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}.Nonempty :=
      ⟨_, univ, rfl, by rw [mo4_mass p hsum n]; linarith⟩
    obtain ⟨A, hA, hAm⟩ := Nat.sInf_mem hne
    rw [← hS] at hA
    have hAsplit := sum_filter_add_sum_filter_not A
      (fun w : Fin n → E => 0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ) (fun w => ∏ k, p (w k))
    have h1 := sum_le_card_nsmul (A.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)) (fun w => ∏ k, p (w k))
        (Real.exp (-(n * (mo4_H p - δ)))) (fun w hw => hupp w (mem_filter.mp hw).2)
    rw [nsmul_eq_mul] at h1
    have hpos := Real.exp_pos (-(n * (mo4_H p - δ)))
    have h1' : (∑ w ∈ A.filter (fun w : Fin n → E =>
        0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ), ∏ k, p (w k)) ≤
        (A.card : ℝ) * Real.exp (-(n * (mo4_H p - δ))) := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
      exact_mod_cast card_filter_le A _
    have h2 : (∑ w ∈ A.filter (fun w : Fin n → E =>
        ¬ (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)), ∏ k, p (w k)) ≤
        ∑ w ∈ univ.filter (fun w : Fin n → E =>
          ¬ (0 < ∏ k, p (w k) ∧ |mo4_T p w| ≤ n * δ)), ∏ k, p (w k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ A))
        (fun w _ _ => hq0 w)
    have h3 : (1 - ε) / 2 ≤ (A.card : ℝ) * Real.exp (-(n * (mo4_H p - δ))) := by
      linarith [min_le_right ε ((1 - ε) / 2)]
    have hexp : Real.exp (-(n * (mo4_H p - δ))) * Real.exp (n * (mo4_H p - δ)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (n * (mo4_H p - δ))).le
    rw [mul_assoc, hexp, mul_one, hA] at h4
    exact h4

theorem OMA.solution : type_of% @OMA.S_mo_423128.main := by
  intro E _ p hp hsum ε hε0 hε1
  rw [Metric.tendsto_atTop]
  intro η hη
  have hc : 0 < (1 - ε) / 2 := by linarith
  have hmn : 0 < min ε ((1 - ε) / 2) := lt_min hε0 hc
  have hV : 0 ≤ mo4_V p := sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))
  have hδ : 0 < η / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    (mo4_V p / (min ε ((1 - ε) / 2) * (η / 2) ^ 2) + 2 * |Real.log ((1 - ε) / 2)| / η + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA1 : 0 ≤ mo4_V p / (min ε ((1 - ε) / 2) * (η / 2) ^ 2) := div_nonneg hV (by positivity)
  have hA2 : 0 ≤ 2 * |Real.log ((1 - ε) / 2)| / η := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : 0 < n := by exact_mod_cast hnR
  have h1 : mo4_V p / (min ε ((1 - ε) / 2) * (η / 2) ^ 2) < n := by linarith
  have h2 : 2 * |Real.log ((1 - ε) / 2)| / η < n := by linarith
  have hb : mo4_V p ≤ min ε ((1 - ε) / 2) * (n * (η / 2) ^ 2) := by
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  have h2' : 2 * |Real.log ((1 - ε) / 2)| < n * η := by
    rwa [div_lt_iff₀ hη] at h2
  obtain ⟨hup, hlo⟩ := mo4_bounds p hp hsum ε (η / 2) hε0 hδ n hn0 hb
  have hcexp : 0 < (1 - ε) / 2 * Real.exp (n * (mo4_H p - η / 2)) :=
    mul_pos hc (Real.exp_pos _)
  have hSpos : (0 : ℝ) < ((OMA.S_mo_423128.coverSize p ε n : ℕ) : ℝ) := lt_of_lt_of_le hcexp hlo
  have hlogup := Real.log_le_log hSpos hup
  rw [Real.log_exp] at hlogup
  have hloglo := Real.log_le_log hcexp hlo
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hloglo
  have habs := neg_abs_le (Real.log ((1 - ε) / 2))
  rw [Real.dist_eq, abs_lt]
  show -η < _ - mo4_H p ∧ _ - mo4_H p < η
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnR]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnR]
    nlinarith
