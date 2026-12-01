import OMAStatements.S_mo_191551

namespace OMA.S_mo_191551

open MeasureTheory Set Filter Metric
open scoped Real FourierTransform Topology ENNReal Interval

private abbrev S := SchwartzMap ℝ ℂ
private noncomputable def bump : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
private noncomputable def β : S :=
  (bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)
private noncomputable def B (j : ℕ) : S := β.compSubConstCLM ℂ (j:ℝ)
private noncomputable def fN (N : ℕ) : S := 𝓕⁻ (∑ j ∈ Finset.range N, B j)
private noncomputable def φ : S := 𝓕⁻ β
private noncomputable def phase (x : ℝ) : ℂ := (Real.fourierChar x : ℂ)
private def band (j : ℤ) : Set ℝ := Ioo (j-1/4) (j+1/4)

private lemma bands : Pairwise fun i j => Disjoint (band i) (band j) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨hi₁,hi₂⟩ ⟨hj₁,hj₂⟩
  rcases lt_or_gt_of_ne hij with h|h
  · have H : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith
  · have H : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith

private lemma B_vanish (j : ℕ) {t : ℝ} (ht : t ∉ band j) : B j t = 0 := by
  change ((bump (t-j) : ℝ) : ℂ) = 0
  apply Complex.ofReal_eq_zero.mpr
  by_contra h
  have hm : t-(j:ℝ) ∈ Function.support bump := h
  rw [bump.support_eq,mem_ball,Real.dist_eq,sub_zero,abs_lt] at hm
  apply ht
  change _ < t ∧ t < _
  change -(1/4:ℝ) < t-j ∧ t-j < 1/4 at hm
  push_cast
  constructor <;> linarith [hm.1,hm.2]

private lemma sum_at (N : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range N, B j : S) t = ∑ j ∈ Finset.range N, B j t := by
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ,ih]

private lemma cut {j N : ℕ} (hj : j < N) :
    piece (fN N) (band j) = (𝓕⁻ (B j) : S) := by
  unfold piece
  rw [← SchwartzMap.fourier_coe, fN, FourierTransform.fourier_fourierInv_eq,SchwartzMap.fourierInv_coe]
  congr 1
  funext t
  by_cases ht : t ∈ band j
  · rw [indicator_of_mem ht,sum_at, Finset.sum_eq_single j]
    · intro i _ hij
      exact B_vanish i (fun h => disjoint_left.mp (bands (by exact_mod_cast hij)) h ht)
    · simp [hj]
  · rw [indicator_of_notMem ht,B_vanish j ht]

private lemma modulation (j : ℕ) (x : ℝ) : (𝓕⁻ (B j) : S) x = phase x ^ j * φ x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, φ, SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
  simp only [Real.inner_apply, Circle.smul_def, smul_eq_mul]
  rw [← integral_add_right_eq_self (fun v : ℝ => (↑(Real.fourierChar (v*x)) : ℂ) * B j v) (j:ℝ)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp [B,phase,add_mul,Real.fourierChar.map_add_eq_mul,← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow, mul_left_comm, mul_assoc]

private lemma phi_pos : 0 < ‖φ 0‖ := by
  have he : φ 0 = ((∫ t : ℝ, bump t : ℝ) : ℂ) := by
    rw [φ,SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
    simp only [inner_zero_right,AddChar.map_zero_eq_one,one_smul]
    exact integral_complex_ofReal (f := fun t : ℝ => bump t)
  rw [he,Complex.norm_of_nonneg (bump.integral_pos (μ := volume)).le]
  exact bump.integral_pos

private noncomputable def energy : ℝ := ∫ t : ℝ, ‖β t‖^2

private lemma f_energy (N : ℕ) : (∫ t, ‖fN N t‖^2) = N*energy := by
  have eqn (t : ℝ) : ‖(∑ j ∈ Finset.range N, B j : S) t‖^2 =
      ∑ j ∈ Finset.range N, ‖B j t‖^2 := by
    rw [sum_at]
    by_cases hm : ∃ j < N, t ∈ band (j:ℤ)
    · obtain ⟨j,hj,ht⟩ := hm
      have hzero (i : ℕ) (hne : i ≠ j) : B i t = 0 :=
        B_vanish i (fun h => disjoint_left.mp (bands (by exact_mod_cast hne)) h ht)
      rw [Finset.sum_eq_single j (fun i _ hi => hzero i hi) (by simp [hj]),
        Finset.sum_eq_single j (fun i _ hi => by simp [hzero i hi]) (by simp [hj])]
    · push Not at hm
      have hzero (i : ℕ) (hi : i ∈ Finset.range N) := B_vanish i (hm i (Finset.mem_range.mp hi))
      rw [Finset.sum_eq_zero hzero]
      simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact (Finset.sum_eq_zero (fun i hi => by rw [hzero i hi]; simp)).symm
  rw [← SchwartzMap.integral_norm_sq_fourier (fN N)]
  simp only [fN,FourierTransform.fourier_fourierInv_eq,eqn]
  rw [integral_finsetSum]
  · have he (j : ℕ) : (∫ t, ‖B j t‖^2) = energy :=
      integral_sub_right_eq_self (fun t : ℝ => ‖β t‖^2) (j:ℝ)
    simp [he]
  · intro i _
    exact ((B i).memLp 2).norm.integrable_sq

private noncomputable def symbol (N : ℕ) (j k : ℤ) : ℂ :=
  if 0 ≤ j ∧ 0 ≤ k ∧ j+k < (N:ℤ) then 1/2 else 0

private noncomputable def tri (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (N-j), z^(j+k)

private lemma tsum_range_int (N : ℕ) (f : ℤ → ℂ)
    (hf : ∀ i : ℤ, ¬(0 ≤ i ∧ i < (N:ℤ)) → f i = 0) :
    ∑' i, f i = ∑ j ∈ Finset.range N, f (j:ℤ) := by
  rw [tsum_eq_sum (s := (Finset.range N).map Nat.castEmbedding) (fun i hi => hf i (by
    rintro ⟨h₀,hN⟩
    apply hi
    exact Finset.mem_map.mpr ⟨i.toNat,Finset.mem_range.mpr (by omega),Int.toNat_of_nonneg h₀⟩))]
  simp

private lemma output (N : ℕ) (x : ℝ) :
    op band band (symbol N) (fN N) (fN N) x = (1/2:ℂ)*(φ x)^2 * tri N (phase x) := by
  unfold op
  rw [tsum_range_int N _ (by
    intro i hi
    have h (k : ℤ) : ¬(0 ≤ i ∧ 0 ≤ k ∧ i+k < (N:ℤ)) := by omega
    simp only [symbol,if_neg (h _),zero_mul,tsum_zero])]
  rw [tri,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [tsum_range_int (N-j) _ (by
    intro i hi
    have h : ¬(0 ≤ (j:ℤ) ∧ 0 ≤ i ∧ (j:ℤ)+i < N) := by omega
    simp only [symbol,if_neg h,zero_mul]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [symbol,if_pos (by omega),cut hj',cut (show k < N by omega),modulation,modulation,pow_add]
  ring

private lemma triangle_est (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hN : 4 ≤ N*‖z-1‖) :
    (N:ℝ) ≤ 2*‖tri N z‖*‖z-1‖ := by
  let D := ∑ i ∈ Finset.range N, z^i
  have ht : tri N z * (z-1) = (N:ℂ)*z^N - D := by
    unfold tri
    rw [Finset.sum_mul]
    calc
      _ = ∑ j ∈ Finset.range N, (z^N - z^j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp_rw [pow_add,← Finset.mul_sum]
        rw [mul_assoc,geom_sum_mul, mul_sub,← pow_add]
        rw [Nat.add_sub_of_le (Finset.mem_range.mp hj).le, mul_one]
      _ = _ := by simp [D,Finset.sum_sub_distrib]
  have hD : ‖D‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    calc
      _ ≤ ‖z^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by simp [hz]; norm_num
  have hz' : 0 < ‖z-1‖ := by by_contra! h; have he := le_antisymm h (norm_nonneg _); rw [he] at hN; norm_num at hN
  have hDN : 2*‖D‖ ≤ N := by
    apply (mul_le_mul_iff_of_pos_right hz').mp
    nlinarith
  have hsum : (N:ℝ) ≤ ‖tri N z‖*‖z-1‖ + ‖D‖ := by
    have he : (N:ℂ)*z^N = tri N z*(z-1)+D := by rw [ht]; ring
    have hh := norm_add_le (tri N z*(z-1)) D
    rw [← he,norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_natCast] at hh
    exact hh
  linarith

private lemma phase_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    4*x ≤ ‖phase x-1‖ ∧ ‖phase x-1‖ ≤ 2*Real.pi*x := by
  have he : phase x = Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ)) := by
    rw [phase,Real.fourierChar_apply,mul_comm]
  rw [he]
  constructor
  · rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have hsin := Real.le_sin_mul (x := 2*x) (by positivity) (by linarith)
    have eqn : (2*Real.pi*x)/2 = Real.pi/2*(2*x) := by ring
    rw [eqn]
    exact (show 4*x ≤ 2*Real.sin (Real.pi/2*(2*x)) by linarith).trans (le_abs_self _)
  · simpa [Real.norm_eq_abs,abs_of_nonneg hx,abs_of_pos Real.pi_pos] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*x))

private lemma quantitative {N : ℕ} {c x : ℝ} (hc : 0 < c) (hφ : c ≤ ‖φ x‖)
    (hx : 0 < x) (hh : x ≤ 1/2) (hNx : 1 ≤ N*x) :
    (N:ℝ)*c^2/(8*Real.pi) * x⁻¹ ≤
      ‖op band band (symbol N) (fN N) (fN N) x‖ := by
  obtain ⟨hlo,hhi⟩ := phase_bounds hx.le hh
  have h₁ : 4 ≤ (N:ℝ)*‖phase x-1‖ := by
    have := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) N)
    linarith
  have ht := triangle_est N (Circle.norm_coe (Real.fourierChar x)) h₁
  change (N:ℝ) ≤ 2*‖tri N (phase x)‖*‖phase x-1‖ at ht
  have h₂ : (N:ℝ) ≤ 4*Real.pi*x*‖tri N (phase x)‖ := by
    have := mul_le_mul_of_nonneg_right hhi (norm_nonneg (tri N (phase x)))
    linarith
  rw [output,norm_mul,norm_mul,norm_pow]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  rw [← div_eq_mul_inv,div_le_iff₀ hx,div_le_iff₀ (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg c)
  have h₄ := mul_le_mul_of_nonneg_right (show c^2 ≤ ‖φ x‖^2 by nlinarith [mul_self_le_mul_self hc.le hφ])
    (mul_nonneg (mul_nonneg Real.pi_pos.le hx.le) (norm_nonneg (tri N (phase x))))
  nlinarith

end OMA.S_mo_191551

open OMA.S_mo_191551 MeasureTheory Set Filter Metric
open scoped ENNReal Topology Interval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191551.main) := by
  rintro ⟨A,H⟩
  let c : ℝ := ‖φ 0‖/2
  have hc : 0 < c := half_pos phi_pos
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), c < ‖φ x‖ :=
    continuousAt_const.eventually_lt φ.continuous.norm.continuousAt (by dsimp [c]; linarith [phi_pos])
  obtain ⟨δ,hδ,hφ⟩ := Metric.mem_nhds_iff.mp hev
  let b := min (δ/2) (1/2)
  have hb : 0 < b := lt_min (half_pos hδ) (by norm_num)
  have hbδ : b < δ := (min_le_left _ _).trans_lt (by linarith)
  have hI : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  let L := 1 + 8*Real.pi*(A:ℝ)*energy/c^2
  have hL : 0 < L := by dsimp [L]; positivity
  let a := b / Real.exp L
  have ha : 0 < a := div_pos hb (Real.exp_pos _)
  have hab : a ≤ b := (div_le_self hb.le (Real.one_le_exp hL.le))
  have logeq : Real.log (b/a) = L := by
    change Real.log (b/(b/Real.exp L)) = L
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hb.ne',Real.log_exp]
  obtain ⟨N,hN⟩ := exists_nat_gt a⁻¹
  have hNpos : 0 < (N:ℝ) := (inv_pos.mpr ha).trans hN
  have uniform := H band band (fun _ => measurableSet_Ioo) (fun _ => measurableSet_Ioo)
    bands bands (symbol N) (fun j k => by unfold symbol; split <;> norm_num)
    (fN N) (fN N)
  rw [f_energy,mul_assoc,← pow_two,Real.sq_sqrt (mul_nonneg hNpos.le hI)] at uniform
  let C := (N:ℝ)*c^2/(8*Real.pi)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : C*x⁻¹ ≤ ‖op band band (symbol N) (fN N) (fN N) x‖ := by
    have hx₀ := ha.trans_le hx.1
    have hNx : 1 ≤ (N:ℝ)*x := by
      have hd := mul_lt_mul_of_pos_right hN ha
      rw [inv_mul_cancel₀ ha.ne'] at hd
      exact hd.le.trans (mul_le_mul_of_nonneg_left hx.1 hNpos.le)
    exact quantitative hc ((hφ (by simpa [mem_ball, Real.dist_eq,abs_of_pos hx₀] using hx.2.trans_lt hbδ)).le)
      hx₀ (hx.2.trans (min_le_right _ _)) hNx
  have hi : IntegrableOn (fun x : ℝ => C*x⁻¹) (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => ne_of_gt (ha.trans_le hx.1)))).integrableOn_Icc
  have lower : ENNReal.ofReal (∫ x in Icc a b, C*x⁻¹) ≤ ENNReal.ofReal ((A:ℝ)*(N*energy)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ (fun x hx => mul_nonneg hC (inv_nonneg.mpr ((ha.trans_le hx.1).le)))))]
    refine le_trans ?_ uniform
    refine le_trans ?_ (setLIntegral_le_lintegral (Icc a b) _)
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact ae_of_all _ fun x hx => by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hbound x hx)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb,logeq,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at lower
  dsimp [C,L] at lower
  field_simp [hc.ne',Real.pi_ne_zero] at lower
  nlinarith [mul_pos hNpos (sq_pos_of_pos hc)]
