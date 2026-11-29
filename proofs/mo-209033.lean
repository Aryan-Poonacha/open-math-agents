import OMAStatements.S_mo_209033

open Filter Topology

noncomputable def aH (n : ℕ) (t : ℝ) : ℝ :=
  t * Real.log (n + 1) - ∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 4 + j))

noncomputable def aD (k : ℕ) (t : ℝ) : ℝ := aH (k + 1) t - aH k t

noncomputable def ah (t : ℝ) : ℝ := aH 0 t + ∑' k, aD k t

noncomputable def aphi (t : ℝ) : ℝ := ah t - t * Real.log Real.pi

noncomputable def aF (t : ℝ) : ℝ :=
  Real.exp (Real.log 2 / 2) * Real.cos (aphi t) - Real.cos (aphi t + 2 * t * Real.log 2)

theorem aD_eq (k : ℕ) (t : ℝ) :
    aD k t = t * (Real.log (k + 2) - Real.log (k + 1)) - Real.arctan (t / (k + 9 / 4)) := by
  simp only [aD, aH, Finset.sum_range_succ]
  push_cast
  ring_nf

theorem arctan_le' {v : ℝ} (hv : 0 ≤ v) : Real.arctan v ≤ v := by
  have h := Real.le_tan (Real.arctan_nonneg.mpr hv) (Real.arctan_lt_pi_div_two v)
  rwa [Real.tan_arctan] at h

theorem arctan_ge' {v : ℝ} (hv : 0 ≤ v) : v - v ^ 2 ≤ Real.arctan v := by
  have h := Real.sin_le (Real.arctan_nonneg.mpr hv)
  rw [Real.sin_arctan] at h
  have hs : √(1 + v ^ 2) ≤ 1 + v := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hpos : 0 < √(1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : v / (1 + v) ≤ v / √(1 + v ^ 2) := div_le_div_of_nonneg_left hv hpos hs
  have h2 : v - v ^ 2 ≤ v / (1 + v) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [pow_nonneg hv 3]
  linarith

theorem aD_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ aD k t := by
  rw [aD_eq]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1 / ((k:ℝ) + 2) ≤ Real.log (k + 2) - Real.log (k + 1) := by
    have := Real.one_sub_inv_le_log_of_pos (x := ((k:ℝ) + 2) / (k + 1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have h2 : Real.arctan (t / (k + 9 / 4)) ≤ t / (k + 2) := by
    refine (arctan_le' (by positivity)).trans ?_
    gcongr
    linarith
  have h3 : t * (1 / ((k:ℝ) + 2)) ≤ t * (Real.log (k + 2) - Real.log (k + 1)) := by gcongr
  have h4 : t * (1 / ((k:ℝ) + 2)) = t / (k + 2) := by ring
  linarith

theorem aD_le (k : ℕ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    aD k t ≤ (2 * T + T ^ 2) * (1 / ((k:ℝ) + 1) ^ 2) := by
  rw [aD_eq]
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hT0 : 0 ≤ T := ht.trans hT
  have h1 : Real.log (k + 2) - Real.log (k + 1) ≤ 1 / ((k:ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (x := ((k:ℝ) + 2) / (k + 1)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have h2 := arctan_ge' (v := t / (k + 9 / 4)) (by positivity)
  have h3 : t * (Real.log (k + 2) - Real.log (k + 1)) ≤ t * (1 / ((k:ℝ) + 1)) := by gcongr
  have h4 : t * (1 / ((k:ℝ) + 1)) - t / (k + 9 / 4) = (5 / 4) * t / (((k:ℝ) + 1) * (k + 9 / 4)) := by
    field_simp; ring
  have h5 : (5 / 4) * t / (((k:ℝ) + 1) * (k + 9 / 4)) ≤ 2 * T / ((k:ℝ) + 1) ^ 2 := by
    rw [sq]; gcongr <;> linarith
  have h6 : (t / ((k:ℝ) + 9 / 4)) ^ 2 ≤ T ^ 2 / ((k:ℝ) + 1) ^ 2 := by
    rw [div_pow]; gcongr; linarith
  have h7 : (2 * T + T ^ 2) * (1 / ((k:ℝ) + 1) ^ 2) = 2 * T / ((k:ℝ) + 1) ^ 2 + T ^ 2 / ((k:ℝ) + 1) ^ 2 := by ring
  linarith

theorem aD_bound_summable (C : ℝ) : Summable (fun k : ℕ => C * (1 / ((k:ℝ) + 1) ^ 2)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine (h.mul_left C).congr fun k => ?_
  push_cast; rfl

theorem aD_summable {t : ℝ} (ht : 0 ≤ t) : Summable (fun k => aD k t) :=
  Summable.of_nonneg_of_le (fun k => aD_nonneg k ht) (fun k => aD_le k ht le_rfl) (aD_bound_summable _)

theorem aH_cont (n : ℕ) : Continuous (aH n) := by
  unfold aH
  exact (continuous_id.mul continuous_const).sub
    (continuous_finsetSum _ fun j _ => Real.continuous_arctan.comp (continuous_id.div_const _))

theorem aD_cont (k : ℕ) : Continuous (aD k) := by
  unfold aD
  exact (aH_cont (k + 1)).sub (aH_cont k)

theorem ah_contOn (T : ℝ) : ContinuousOn ah (Set.Icc 0 T) := by
  refine (aH_cont 0).continuousOn.add ?_
  refine continuousOn_tsum (fun k => (aD_cont k).continuousOn) (aD_bound_summable (2 * T + T ^ 2)) ?_
  intro k t ht
  rw [Real.norm_of_nonneg (aD_nonneg k ht.1)]
  exact aD_le k ht.1 ht.2

theorem aH_sum (n : ℕ) (t : ℝ) : aH 0 t + ∑ k ∈ Finset.range n, aD k t = aH n t := by
  have := Finset.sum_range_sub (fun k => aH k t) n
  simp only [aD]; rw [this]; ring

theorem aH_tendsto {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => aH n t) atTop (𝓝 (ah t)) := by
  have h := ((aD_summable ht).hasSum.tendsto_sum_nat).const_add (aH 0 t)
  simp only [aH_sum] at h
  exact h

theorem aH_le_ah (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : aH n t ≤ ah t := by
  rw [← aH_sum n t]; unfold ah
  have := (aD_summable ht).sum_le_tsum (Finset.range n) (fun k _ => aD_nonneg k ht)
  linarith

theorem aH_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t * Real.log (n + 1) - (n + 2) * (Real.pi / 2) ≤ aH n t := by
  unfold aH
  have : ∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 4 + j)) ≤
      ∑ j ∈ Finset.range (n + 2), (Real.pi / 2) :=
    Finset.sum_le_sum fun j _ => (Real.arctan_lt_pi_div_two _).le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith

open Complex in
theorem afactor {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (u : ℂ) - t * I = exp (-2 * (Real.arctan (t / u) : ℂ) * I) * ((u : ℂ) + t * I) := by
  set x : ℝ := t / u with hx
  set ρ : ℝ := √(1 + x ^ 2) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ2 : (ρ : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 1 + x ^ 2 by positivity)
  have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have e2 : exp (-(Real.arctan x : ℂ) * I) = (1 - x * I) / ρ := by
    rw [← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have e3 : exp (-2 * (Real.arctan x : ℂ) * I) = (1 - x * I) / ρ * ((1 - x * I) / ρ) := by
    rw [← e2, ← exp_add]; congr 1; ring
  have ht' : t = x * u := by rw [hx]; field_simp
  have ht : (t : ℂ) = x * u := by exact_mod_cast ht'
  rw [e3, ht]
  field_simp
  linear_combination ((u : ℂ) * (1 - x * I)) * hρ2 + ((u : ℂ) * (1 - x * I) * x ^ 2) * I_sq

open Complex in
theorem aseq (n : ℕ) (t : ℝ) :
    GammaSeq (1 / 4 - t * I) (n + 1) =
      exp (-2 * (aH n t : ℂ) * I) * GammaSeq (1 / 4 + t * I) (n + 1) := by
  have hlog : Complex.log ((n + 1 : ℕ) : ℂ) = (Real.log ((n : ℝ) + 1) : ℂ) := by
    rw [← natCast_log]; push_cast; rfl
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow : ((n + 1 : ℕ) : ℂ) ^ ((1 / 4 : ℂ) - t * I) =
      exp (-2 * ((t * Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * I) *
        ((n + 1 : ℕ) : ℂ) ^ ((1 / 4 : ℂ) + t * I) := by
    rw [cpow_def_of_ne_zero hne, cpow_def_of_ne_zero hne, hlog, ← exp_add]
    congr 1; push_cast; ring
  have hprod : ∏ j ∈ Finset.range (n + 1 + 1), ((1 / 4 : ℂ) - t * I + j) =
      exp (-2 * ((∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 4 + j)) : ℝ) : ℂ) * I) *
        ∏ j ∈ Finset.range (n + 1 + 1), ((1 / 4 : ℂ) + t * I + j) := by
    have : ∀ j ∈ Finset.range (n + 1 + 1), ((1 / 4 : ℂ) - t * I + j) =
        exp (-2 * (Real.arctan (t / (1 / 4 + j)) : ℂ) * I) * ((1 / 4 : ℂ) + t * I + j) := by
      intro j _
      have h := afactor (u := 1 / 4 + j) (by positivity) t
      rw [show ((1 / 4 + (j : ℝ) : ℝ) : ℂ) = 1 / 4 + (j : ℂ) by push_cast; ring] at h
      linear_combination h
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  have hE : exp (-2 * (aH n t : ℂ) * I) =
      exp (-2 * ((t * Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * I) /
        exp (-2 * ((∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 4 + j)) : ℝ) : ℂ) * I) := by
    rw [← exp_sub]; congr 1; simp only [aH]; push_cast; ring
  rw [GammaSeq, GammaSeq, hpow, hprod, hE]
  ring

open Complex in
theorem agamma {t : ℝ} (ht : 0 ≤ t) :
    Gamma (1 / 4 - t * I) = exp (-2 * (ah t : ℂ) * I) * Gamma (1 / 4 + t * I) := by
  have h1 : Tendsto (fun n : ℕ => GammaSeq (1 / 4 - t * I) (n + 1)) atTop
      (𝓝 (Gamma (1 / 4 - t * I))) :=
    (GammaSeq_tendsto_Gamma _).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => GammaSeq (1 / 4 + t * I) (n + 1)) atTop
      (𝓝 (Gamma (1 / 4 + t * I))) :=
    (GammaSeq_tendsto_Gamma _).comp (tendsto_add_atTop_nat 1)
  have hc : Continuous (fun x : ℝ => exp (-2 * (x : ℂ) * I)) := by fun_prop
  have h3 : Tendsto (fun n : ℕ => exp (-2 * (aH n t : ℂ) * I)) atTop
      (𝓝 (exp (-2 * (ah t : ℂ) * I))) := (hc.tendsto _).comp (aH_tendsto ht)
  exact tendsto_nhds_unique h1 ((h3.mul h2).congr fun n => (aseq n t).symm)

open Complex in
theorem achi {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℂ) ^ ((1 / 2 : ℂ) + 2 * t * I) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) + 2 * t * I - 1) *
        sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + 2 * t * I) / 2) *
        Gamma (1 - ((1 / 2 : ℂ) + 2 * t * I)) = exp (-2 * (aphi t : ℂ) * I) := by
  set s : ℂ := (1 / 2 : ℂ) + 2 * t * I with hs
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlogpi : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (ofReal_log Real.pi_pos.le).symm
  have hre : ∀ n : ℕ, 1 - s ≠ -(2 * (n : ℂ) + 1) := by
    intro n h
    have := congrArg re h
    simp [hs] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1 := Gammaℝ_div_Gammaℝ_one_sub hre
  rw [sub_sub_cancel, Gammaℂ_def] at h1
  have h2 : cos ((Real.pi : ℂ) * (1 - s) / 2) = sin ((Real.pi : ℂ) * s / 2) := by
    rw [← Complex.cos_pi_div_two_sub]; congr 1; ring
  have h3 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    have := mul_cpow_ofReal_nonneg (show (0:ℝ) ≤ 2 by norm_num) Real.pi_pos.le (s - 1)
    push_cast at this
    rw [neg_sub]; exact this
  have h4 : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    rw [cpow_sub _ _ (two_ne_zero), cpow_one]; ring
  have h5 : (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * sin ((Real.pi : ℂ) * s / 2) * Gamma (1 - s) =
      Gammaℝ (1 - s) / Gammaℝ s := by
    rw [h1, h2, h3, ← h4]; ring
  have hG : Gamma ((1 / 4 : ℂ) + t * I) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp)
  rw [h5, Gammaℝ_def, Gammaℝ_def, cpow_def_of_ne_zero hpi, cpow_def_of_ne_zero hpi, hlogpi,
    show (1 - s) / 2 = (1 / 4 : ℂ) - t * I by rw [hs]; ring,
    show s / 2 = (1 / 4 : ℂ) + t * I by rw [hs]; ring, agamma ht,
    div_eq_iff (mul_ne_zero (exp_ne_zero _) hG)]
  have : exp ((Real.log Real.pi : ℂ) * (-(1 - s) / 2)) * exp (-2 * (ah t : ℂ) * I) =
      exp (-2 * (aphi t : ℂ) * I) * exp ((Real.log Real.pi : ℂ) * (-s / 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; rw [hs]; simp only [aphi]; push_cast; ring
  linear_combination (Gamma ((1 / 4 : ℂ) + t * I)) * this

open Complex in
theorem arat {t : ℝ} (h : aF t = 0) :
    exp (-2 * (aphi t : ℂ) * I) +
      ((2 : ℂ) ^ ((1 / 2 : ℂ) + 2 * t * I) - (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + 2 * t * I) - 1)) /
        ((2 : ℂ) ^ ((1 / 2 : ℂ) + 2 * t * I) - 1) = 0 := by
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [ofReal_log (by norm_num)]; norm_num
  set c : ℝ := Real.log 2 with hc
  have hcpos : 0 < c := Real.log_pos one_lt_two
  set E : ℝ := Real.exp (c / 2) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  set φ : ℝ := aphi t with hφ
  set p : ℂ := exp ((φ : ℂ) * I) with hp
  set q : ℂ := exp (-(φ : ℂ) * I) with hq
  set e : ℂ := exp (((2 * t * c : ℝ) : ℂ) * I) with he
  set e' : ℂ := exp (-((2 * t * c : ℝ) : ℂ) * I) with he'
  have hpq : p * q = 1 := by rw [hp, hq, ← exp_add]; simp
  have hee : e * e' = 1 := by rw [he, he', ← exp_add]; simp
  have hw : (2 : ℂ) ^ ((1 / 2 : ℂ) + 2 * t * I) = E * e := by
    rw [cpow_def_of_ne_zero two_ne_zero, hlog2, hE, he, ofReal_exp, ← exp_add]
    congr 1; push_cast; ring
  have hw2 : (2 : ℂ) ^ (2 * ((1 / 2 : ℂ) + 2 * t * I) - 1) = e ^ 2 := by
    rw [cpow_def_of_ne_zero two_ne_zero, hlog2, he, sq, ← exp_add]
    congr 1; push_cast; ring
  have hq2 : exp (-2 * (φ : ℂ) * I) = q ^ 2 := by
    rw [hq, sq, ← exp_add]; congr 1; ring
  have hden : (E : ℂ) * e - 1 ≠ 0 := by
    intro h0
    have h1 : (E : ℂ) * e = 1 := by linear_combination h0
    have h2 := congrArg norm h1
    rw [norm_mul, he, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    simp at h2
    linarith
  have hF : (E : ℂ) * (p + q) = p * e + q * e' := by
    have h' : E * Real.cos φ = Real.cos (φ + 2 * t * c) := by
      simp only [aF] at h; rw [hφ, hE, hc]; linarith
    have h'' : (E : ℂ) * Complex.cos φ = Complex.cos ((φ : ℂ) + ((2 * t * c : ℝ) : ℂ)) := by
      exact_mod_cast h'
    rw [Complex.cos, Complex.cos] at h''
    have a1 : exp (((φ : ℂ) + ((2 * t * c : ℝ) : ℂ)) * I) = p * e := by
      rw [hp, he, ← exp_add]; congr 1; ring
    have a2 : exp (-((φ : ℂ) + ((2 * t * c : ℝ) : ℂ)) * I) = q * e' := by
      rw [hq, he', ← exp_add]; congr 1; ring
    rw [a1, a2] at h''
    linear_combination 2 * h''
  rw [hw, hw2, hq2, add_div' _ _ _ hden, div_eq_zero_iff]
  left
  linear_combination (q * e) * hF + (e ^ 2 - E * e) * hpq + q ^ 2 * hee

theorem aF_contOn (T : ℝ) : ContinuousOn aF (Set.Icc 0 T) := by
  have hphi : ContinuousOn aphi (Set.Icc 0 T) :=
    (ah_contOn T).sub (continuous_id.mul continuous_const).continuousOn
  unfold aF
  exact (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hphi)).sub
    (Real.continuous_cos.comp_continuousOn
      (hphi.add ((continuous_const.mul continuous_id).mul continuous_const).continuousOn))

theorem aphi_lower {t : ℝ} (ht : 0 ≤ t) : t * (5 / 9) - 5 * Real.pi ≤ aphi t := by
  have h1 := aH_lower 8 ht
  have h2 := aH_le_ah 8 ht
  have h3 : 5 / 9 ≤ Real.log 9 - Real.log Real.pi := by
    have := Real.one_sub_inv_le_log_of_pos (x := 9 / Real.pi) (by positivity)
    rw [Real.log_div (by norm_num) Real.pi_ne_zero] at this
    have hp : (9 / Real.pi)⁻¹ ≤ 4 / 9 := by
      rw [inv_div]; linarith [Real.pi_lt_four]
    linarith
  have h4 : t * (5 / 9) ≤ t * (Real.log 9 - Real.log Real.pi) := by gcongr
  unfold aphi
  norm_num at h1
  nlinarith [Real.pi_pos]

theorem aF_at {t : ℝ} {k : ℕ} (h : aphi t = k * Real.pi) :
    aF t = (-1) ^ k * (Real.exp (Real.log 2 / 2) - Real.cos (2 * t * Real.log 2)) := by
  unfold aF
  rw [h, Real.cos_nat_mul_pi, add_comm, Real.cos_add_nat_mul_pi]
  ring

theorem aZero (M : ℝ) (hM : 0 ≤ M) : ∃ t, M ≤ t ∧ aF t = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (aphi M / Real.pi)
  have hkM : aphi M ≤ k * Real.pi := by
    rwa [div_le_iff₀ Real.pi_pos] at hk
  set T : ℝ := M + 9 / 5 * ((k + 6) * Real.pi) with hT
  have hMT : M ≤ T := by rw [hT]; have := Real.pi_pos; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hT0 : 0 ≤ T := hM.trans hMT
  have hTk : (k + 1) * Real.pi ≤ aphi T := by
    refine le_trans ?_ (aphi_lower hT0)
    rw [hT]; nlinarith [Real.pi_pos]
  have hphi : ContinuousOn aphi (Set.Icc M T) :=
    ((ah_contOn T).sub (continuous_id.mul continuous_const).continuousOn).mono
      (Set.Icc_subset_Icc_left hM)
  obtain ⟨a, ha, hak⟩ := intermediate_value_Icc hMT hphi
    (show (k : ℝ) * Real.pi ∈ Set.Icc (aphi M) (aphi T) from
      ⟨hkM, by nlinarith [Real.pi_pos]⟩)
  obtain ⟨b, hb, hbk⟩ := intermediate_value_Icc hMT hphi
    (show ((k + 1 : ℕ) : ℝ) * Real.pi ∈ Set.Icc (aphi M) (aphi T) from
      ⟨by push_cast; nlinarith [Real.pi_pos], by push_cast; exact hTk⟩)
  have hsub : Set.uIcc a b ⊆ Set.Icc 0 T := fun x hx => by
    have := Set.uIcc_subset_Icc ha hb hx
    exact ⟨hM.trans this.1, this.2⟩
  have hE : 1 < Real.exp (Real.log 2 / 2) :=
    Real.one_lt_exp_iff.mpr (by have := Real.log_pos one_lt_two; positivity)
  have hpa : 0 < Real.exp (Real.log 2 / 2) - Real.cos (2 * a * Real.log 2) := by
    linarith [Real.cos_le_one (2 * a * Real.log 2)]
  have hpb : 0 < Real.exp (Real.log 2 / 2) - Real.cos (2 * b * Real.log 2) := by
    linarith [Real.cos_le_one (2 * b * Real.log 2)]
  have hFa := aF_at hak
  have hFb := aF_at hbk
  have h0 : (0 : ℝ) ∈ Set.uIcc (aF a) (aF b) := by
    rw [hFa, hFb, pow_succ]
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow]
      exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    · rw [ho.neg_one_pow]
      exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc ((aF_contOn T).mono hsub) h0
  exact ⟨x, (Set.uIcc_subset_Icc ha hb hx).1, hx0⟩

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  have hZ : {t : ℝ | 0 ≤ t ∧ aF t = 0}.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨t, ht, h0⟩ := aZero (max B 0 + 1) (by positivity)
    have h1 : 0 ≤ t := le_trans (by positivity) ht
    have := hB (show t ∈ {t : ℝ | 0 ≤ t ∧ aF t = 0} from ⟨h1, h0⟩)
    linarith [le_max_left B 0]
  have hinj : Set.InjOn (fun t : ℝ => (1 / 2 : ℂ) + 2 * t * Complex.I)
      {t : ℝ | 0 ≤ t ∧ aF t = 0} := by
    intro x _ y _ hxy
    have := congrArg Complex.im hxy
    simpa using this
  refine (hZ.image hinj).mono ?_
  rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
  refine ⟨by simp, ?_⟩
  rw [achi ht]
  exact arat h0
