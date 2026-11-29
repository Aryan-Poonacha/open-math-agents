import OMAStatements.S_mo_125813
open Filter Topology Finset

namespace OMA.P_mo_125813

theorem choose_succ' (g : ℝ) (k : ℕ) :
    Ring.choose g (k + 1) = Ring.choose g k * (g - k) / (k + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, pow_one, pow_zero]
  push_cast
  field_simp
  simp

/-- Coefficients of `1 - (1 - u) ^ g`. -/
noncomputable def c (g : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else -((-1) ^ k * Ring.choose g k)

theorem c_succ_succ (g : ℝ) (k : ℕ) : c g (k + 2) = c g (k + 1) * ((k + 1 : ℝ) - g) / (k + 2) := by
  simp only [c, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, one_ne_zero, if_false]
  rw [show k + 2 = (k + 1) + 1 from rfl, choose_succ' g (k + 1)]
  push_cast
  field_simp
  ring

theorem c_nonneg {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (k : ℕ) : 0 ≤ c g k := by
  rcases k with _ | k
  · simp [c]
  · induction k with
    | zero => simp [c, hg0.le]
    | succ k ih =>
      rw [c_succ_succ]
      have : (0 : ℝ) ≤ (k + 1 : ℝ) - g := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      positivity

theorem hasSum_c (g : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k => c g k * u ^ k) (1 - (1 - u) ^ g) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := g)).hasSum (y := -u)
    (by
      have h0 : ‖u‖₊ < 1 := by
        rw [← NNReal.coe_lt_coe]
        simpa using hu
      simpa [enorm_eq_nnnorm] using h0)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] at h
  have h1 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have h2 := h1.sub h
  rw [← sub_eq_add_neg] at h2
  refine h2.congr_fun ?_ |>.mono_left le_rfl
  intro k
  have hn := neg_pow u k
  by_cases hk : k = 0
  · simp [hk, c]
  · simp only [c, hk, if_false]
    rw [hn]
    ring

theorem hasSum_c_one {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) : HasSum (c g) 1 := by
  have hnn := c_nonneg hg0 hg1
  have hle : ∀ N, ∑ k ∈ range N, c g k ≤ 1 := by
    intro N
    have ht : Tendsto (fun u : ℝ => ∑ k ∈ range N, c g k * u ^ k) (𝓝[<] 1)
        (𝓝 (∑ k ∈ range N, c g k * 1 ^ k)) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)).tendsto 1
    simp only [one_pow, mul_one] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hs := hasSum_c g (u := u) (by rw [abs_of_pos hu.1]; exact hu.2)
    have h1 := sum_le_hasSum (range N) (fun k _ => mul_nonneg (hnn k) (pow_nonneg hu.1.le k)) hs
    have h2 : 0 ≤ (1 - u) ^ g := Real.rpow_nonneg (by linarith [hu.2]) g
    linarith
  have hsum : Summable (c g) := summable_of_sum_range_le hnn hle
  have h1 : ∑' k, c g k ≤ 1 := Real.tsum_le_of_sum_range_le hnn hle
  have h2 : 1 ≤ ∑' k, c g k := by
    have ht : Tendsto (fun u : ℝ => 1 - (1 - u) ^ g) (𝓝[<] 1) (𝓝 (1 - (1 - 1) ^ g)) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hcont : Continuous (fun u : ℝ => 1 - (1 - u) ^ g) :=
        continuous_const.sub
          ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hg0.le))
      exact hcont.tendsto 1
    rw [sub_self, Real.zero_rpow hg0.ne', sub_zero] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hs := hasSum_c g (u := u) (by rw [abs_of_pos hu.1]; exact hu.2)
    exact hasSum_le (fun k => by
      have h3 : u ^ k ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
      nlinarith [hnn k]) hs hsum.hasSum
  have h3 : ∑' k, c g k = 1 := le_antisymm h1 h2
  rw [← h3]
  exact hsum.hasSum

theorem two_cos_pow (x : ℝ) (n : ℕ) :
    (2 * Real.cos x) ^ n
      = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * Real.cos ((2 * (j : ℝ) - (n : ℝ)) * x) := by
  have h : (((2 * Real.cos x) ^ n : ℝ) : ℂ) = ∑ j ∈ range (n + 1),
      ((n.choose j : ℝ) : ℂ) * Complex.exp ((((2 * (j : ℝ) - (n : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [Complex.two_cos, add_pow]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast [Nat.cast_sub hj']
    ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h2]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The frequency attached to the pair `(k, j)`. -/
def freq (p : ℕ × ℕ) : ℕ := ((p.2 : ℤ) - (p.1 : ℤ)).natAbs

/-- The weight attached to the pair `(k, j)`. -/
noncomputable def w (g : ℝ) (p : ℕ × ℕ) : ℝ :=
  c g p.1 * (2 / 4 ^ p.1 * ((2 * p.1).choose p.2 : ℝ))

/-- The sequence of the answer. -/
noncomputable def θ (g : ℝ) (m : ℕ) : ℝ := ∑' b : freq ⁻¹' {m}, w g b

theorem inner_sum (x : ℝ) (k : ℕ) :
    ∑ j ∈ range (2 * k + 1),
        (2 / 4 ^ k * ((2 * k).choose j : ℝ)) * Real.sin ((freq (k, j) : ℝ) * x) ^ 2
      = 1 - Real.cos x ^ (2 * k) := by
  have e : ∀ j ∈ range (2 * k + 1),
      (2 / 4 ^ k * ((2 * k).choose j : ℝ)) * Real.sin ((freq (k, j) : ℝ) * x) ^ 2
        = (1 / 4 ^ k) * (((2 * k).choose j : ℝ)
          - ((2 * k).choose j : ℝ) * Real.cos ((2 * (j : ℝ) - ((2 * k : ℕ) : ℝ)) * x)) := by
    intro j _
    have hs : Real.sin ((freq (k, j) : ℝ) * x) ^ 2 = Real.sin (((j : ℝ) - k) * x) ^ 2 := by
      simp only [freq, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
      rcases abs_choice ((j : ℝ) - k) with h | h <;> rw [h]
      rw [neg_mul, Real.sin_neg, neg_sq]
    have hc : Real.cos ((2 * (j : ℝ) - ((2 * k : ℕ) : ℝ)) * x)
        = 1 - 2 * Real.sin (((j : ℝ) - k) * x) ^ 2 := by
      rw [show ((2 * (j : ℝ) - ((2 * k : ℕ) : ℝ)) * x : ℝ) = 2 * (((j : ℝ) - k) * x) by
        push_cast; ring, Real.cos_two_mul]
      have h3 := Real.sin_sq_add_cos_sq (((j : ℝ) - k) * x)
      linarith
    rw [hs, hc]
    ring
  have hsum : ∑ j ∈ range (2 * k + 1), ((2 * k).choose j : ℝ) = 4 ^ k := by
    have h3 := Nat.sum_range_choose (2 * k)
    rw [pow_mul] at h3
    exact_mod_cast h3
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [sum_congr rfl e, ← mul_sum, sum_sub_distrib, ← two_cos_pow x (2 * k), hsum, mul_pow, pow_mul,
    pow_mul]
  norm_num
  field_simp

theorem main_hasSum {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (x : ℝ) :
    HasSum (fun m : ℕ => θ g m * Real.sin ((m : ℝ) * x) ^ 2)
      (∑' k, c g k * (1 - Real.cos x ^ (2 * k))) := by
  have hnn := c_nonneg hg0 hg1
  have hc1 := hasSum_c_one hg0 hg1
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ → ℝ, f = fun p => w g p * Real.sin ((freq p : ℝ) * x) ^ 2 :=
    ⟨_, rfl⟩
  have hf0 : 0 ≤ f := fun p => by
    rw [hf]
    exact mul_nonneg (mul_nonneg (hnn p.1) (by positivity)) (sq_nonneg _)
  have hin : ∀ k, HasSum (fun j => f (k, j)) (c g k * (1 - Real.cos x ^ (2 * k))) := by
    intro k
    have h : HasSum (fun j => f (k, j)) (∑ j ∈ range (2 * k + 1), f (k, j)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by
        have h5 : 2 * k < j := by simpa using hj
        simp [hf, w, Nat.choose_eq_zero_of_lt h5])
    convert h using 1
    rw [← inner_sum x k, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hf, w]
    ring
  have hk : Summable (fun k => c g k * (1 - Real.cos x ^ (2 * k))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hc1.summable
    · have h1 : Real.cos x ^ (2 * k) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one x)
      exact mul_nonneg (hnn k) (by linarith)
    · have h0 : 0 ≤ Real.cos x ^ (2 * k) := by
        rw [pow_mul]
        positivity
      nlinarith [hnn k]
  have hfs : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    refine ⟨fun k => (hin k).summable, ?_⟩
    have h6 : (fun k => ∑' j, f (k, j)) = fun k => c g k * (1 - Real.cos x ^ (2 * k)) :=
      funext fun k => (hin k).tsum_eq
    rw [h6]
    exact hk
  have htot : ∑' p, f p = ∑' k, c g k * (1 - Real.cos x ^ (2 * k)) :=
    (hfs.hasSum.prod_fiberwise hin).tsum_eq.symm
  have h := hfs.hasSum.tsum_fiberwise freq
  rw [htot] at h
  have e : (fun m : ℕ => θ g m * Real.sin ((m : ℝ) * x) ^ 2)
      = fun m => ∑' b : freq ⁻¹' {m}, f b := by
    funext m
    simp only [θ]
    rw [← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : freq b.1 = m := b.2
    simp only [hf, hb]
  rw [e]
  exact h

theorem total_eq {g : ℝ} (hg0 : 0 < g) (hg1 : g < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi) :
    ∑' k, c g k * (1 - Real.cos x ^ (2 * k)) = Real.sin x ^ (2 * g) := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx1
  have hsc := Real.sin_sq_add_cos_sq x
  have hu : |Real.cos x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have h := (hasSum_c_one hg0 hg1).sub (hasSum_c g hu)
  have e1 : (1 : ℝ) - (1 - (1 - Real.cos x ^ 2) ^ g) = Real.sin x ^ (2 * g) := by
    rw [show (1 : ℝ) - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith, ← Real.rpow_natCast,
      ← Real.rpow_mul hsin.le]
    norm_num
  rw [e1] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [pow_mul]
  ring

end OMA.P_mo_125813

open OMA.P_mo_125813 in
theorem OMA.solution : type_of% @OMA.S_mo_125813.main := by
  intro α h1 h2
  have hg0 : 0 < α / 2 := by linarith
  have hg1 : α / 2 < 1 := by linarith
  refine ⟨θ (α / 2), fun m => tsum_nonneg fun b => ?_,
    fun x => (main_hasSum hg0 hg1 x).summable, 1, one_ne_zero, ?_⟩
  · exact mul_nonneg (c_nonneg hg0 hg1 _) (by positivity)
  · have hev : (fun x : ℝ => Real.sinc x ^ α) =ᶠ[𝓝[>] 0]
        fun x : ℝ => (∑' n : ℕ, θ (α / 2) n * Real.sin ((n : ℝ) * x) ^ 2) / x ^ α := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [(main_hasSum hg0 hg1 x).tsum_eq, total_eq hg0 hg1 hx.1 hx.2,
        Real.sinc_of_ne_zero hx.1.ne', Real.div_rpow hsin.le hx.1.le]
      congr 2
      ring
    refine Tendsto.congr' hev ?_
    have h3 := (Real.continuous_sinc.continuousAt (x := 0)).rpow_const (p := α)
      (Or.inl (by simp [Real.sinc_zero]))
    have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Real.sinc_zero] using h4
