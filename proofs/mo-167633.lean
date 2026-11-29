import OMAStatements.S_mo_167633

namespace Oscillation
open Real Set MeasureTheory Metric
abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable def center : V := PiLp.single 2 0 (1/2)
noncomputable def B : Set V := closedBall center (1/16)

lemma Bcompact : IsCompact B := isCompact_closedBall _ _
lemma Bpos : 0 < volume.real B := by
  apply ENNReal.toReal_pos
  · exact (measure_closedBall_pos volume center (by norm_num : (0:ℝ) < 1/16)).ne'
  · exact Bcompact.measure_lt_top.ne

lemma radius {y : V} (hy : y ∈ B) : |‖y‖ - 1/2| ≤ 1/16 := by
  have h := (abs_norm_sub_norm_le y center).trans (mem_closedBall_iff_norm.mp hy)
  simpa [center, Real.norm_eq_abs] using h

private lemma cover (N r : ℝ) (hr : |r-1/2| ≤ 1/16) :
    1/4 ≤ sin (N*r) ∨ 1/4 ≤ -sin (N*r) ∨
    1/4 ≤ sin ((N+π)*r) ∨ 1/4 ≤ -sin ((N+π)*r) := by
  have hh := abs_sin_sub_sin_le ((N+π)*r) (N*r + π/2)
  rw [sin_add_pi_div_two, show (N+π)*r - (N*r+π/2) = π*(r-1/2) by ring,
    abs_mul, abs_of_pos pi_pos] at hh
  have bound := hh.trans (mul_le_mul_of_nonneg_left hr pi_pos.le)
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := abs_le.mp bound
  have ha : |sin (N*r)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |cos (N*r)| ≤ 1/2 := abs_le.mpr ⟨by linarith [pi_lt_four], by linarith [pi_lt_four]⟩
  have sq (x : ℝ) (hx : |x| ≤ 1/2) : x^2 ≤ (1/2 : ℝ)^2 := by
    simpa using (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hx
  nlinarith [sin_sq_add_cos_sq (N*r), sq _ ha, sq _ hb]

/-- Four closed subsets of the same ball suffice for both frequencies and signs. -/
lemma choose_patch (N : ℝ) :
    ∃ (k s : ℝ) (A : Set V), N ≤ k ∧ |s| = 1 ∧ IsCompact A ∧ A ⊆ B ∧
      volume.real B / 4 ≤ volume.real A ∧ ∀ y ∈ A, 1/4 ≤ s*sin (k*‖y‖) := by
  let k : Fin 4 → ℝ := ![N,N,N+π,N+π]
  let s : Fin 4 → ℝ := ![1,-1,1,-1]
  let A (i : Fin 4) := B ∩ {y : V | 1/4 ≤ s i * sin (k i * ‖y‖)}
  have hc (i) : IsCompact (A i) := Bcompact.inter_right (isClosed_le continuous_const (by fun_prop))
  have hcover : (⋃ i, A i) = B := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro y hy
    apply mem_iUnion.mpr
    rcases cover N ‖y‖ (radius hy) with h | h | h | h
    · exact ⟨0,hy,by simpa [k,s] using h⟩
    · exact ⟨1,hy,by simpa [k,s] using h⟩
    · exact ⟨2,hy,by simpa [k,s] using h⟩
    · exact ⟨3,hy,by simpa [k,s] using h⟩
  have hu := measureReal_iUnion_fintype_le (μ := (volume : Measure V)) A
  rw [hcover] at hu
  have hbig : ∃ i, volume.real B/4 ≤ volume.real (A i) := by
    by_contra! h
    have hlt : ∑ i, volume.real (A i) < ∑ _ : Fin 4, volume.real B/4 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    simp at hlt
    linarith
  obtain ⟨i,hi⟩ := hbig
  refine ⟨k i,s i,A i,?_,?_,hc i,inter_subset_left,hi,fun _ h => h.2⟩
  · fin_cases i <;> simp [k,pi_nonneg]
  · fin_cases i <;> norm_num [s]
end Oscillation

namespace Oscillation
open OMA.S_mo_167633 Set Metric Real MeasureTheory

lemma kernel_bound {k s : ℝ} (hk : 1 ≤ k) (hs : |s|=1)
    {A : Set V} (hA : IsCompact A) (hsub : A ⊆ B)
    (hphase : ∀ y ∈ A, 1/4 ≤ s*sin (k*‖y‖))
    {φ : V → ℂ} (hφ : ∀ x, ‖x‖ < 1 → φ x = 1)
    {x : V} (hx : x ∈ ball 0 (1/(8*k))) :
    volume.real A / 8 ≤ ‖T φ k (A.indicator fun _ => (s:ℂ)) x‖ := by
  have hkpos : 0 < k := by linarith
  have hx' : ‖x‖ < 1/(8*k) := mem_ball_zero_iff.mp hx
  have hx8 : ‖x‖ < 1/8 := hx'.trans_le (by gcongr; linarith)
  have hd (y : V) (hy : y ∈ A) : 0 < ‖x-y‖ ∧ ‖x-y‖ < 1 ∧ |‖x-y‖-‖y‖| ≤ ‖x‖ := by
    have h := abs_norm_sub_norm_le (x-y) (-y)
    rw [norm_neg, sub_neg_eq_add, sub_add_cancel] at h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    obtain ⟨hl',hu'⟩ := abs_le.mp (radius (hsub hy))
    exact ⟨by linarith, by linarith, h⟩
  let F (y : V) := sin (k*‖x-y‖) / ‖x-y‖ * s
  have hF (y : V) (hy : y ∈ A) : 1/8 ≤ F y := by
    obtain ⟨hdpos, hd1, hdr⟩ := hd y hy
    have h := abs_sin_sub_sin_le (k*‖x-y‖) (k*‖y‖)
    rw [← mul_sub, abs_mul, abs_of_pos hkpos] at h
    have phase : |s * sin (k*‖x-y‖) - s * sin (k*‖y‖)| ≤ k*‖x‖ := by
      rw [← mul_sub, abs_mul, hs, one_mul]
      exact h.trans (mul_le_mul_of_nonneg_left hdr hkpos.le)
    have small := (lt_div_iff₀ (show 0 < 8*k by positivity)).mp hx'
    have lo := (abs_le.mp phase).1
    change 1/8 ≤ _ / _ * s
    rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]
    nlinarith only [small,lo,hphase y hy,hd1]
  have cont : ContinuousOn F A := by
    apply ContinuousOn.mul _ continuousOn_const
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (hd y hy).1.ne'
  have hmass : volume.real A/8 ≤ ∫ y in A, F y := by
    calc volume.real A/8 = ∫ _ in A, (1/8:ℝ) := by rw [setIntegral_const, smul_eq_mul]; ring
         _ ≤ _ := setIntegral_mono_on (integrableOn_const hA.measure_lt_top.ne)
           (cont.integrableOn_compact hA) hA.measurableSet hF
  have heq : T φ k (A.indicator fun _ => (s:ℂ)) x = ((∫ y in A, F y : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_indicator hA.measurableSet]
    unfold T
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ A
    · simp [hy, hφ _ (hd y hy).2.1, F]
    · simp [hy]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact hmass.trans (le_abs_self _)

end Oscillation

namespace Oscillation
open OMA.S_mo_167633 Set Metric Real MeasureTheory
open scoped ENNReal

private lemma real_norm_indicator {Y : Type*} [NormedAddCommGroup Y] (c : Y)
    {A : Set V} (hA : MeasurableSet A) :
    (eLpNorm (A.indicator fun _ => c) 2 volume).toReal = ‖c‖ * √(volume.real A) := by
  rw [eLpNorm_indicator_const hA (by norm_num) (by norm_num), ENNReal.toReal_mul,
    toReal_enorm, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, measureReal_def]
  norm_num

/-- Applying the estimate to the signed indicator on its frequency patch
bounds the frequency by a constant independent of the chosen patch. -/
lemma frequency_bound (k s C : ℝ) (hk : 1 ≤ k) (hs : |s|=1) (hC : 0 < C)
    (A : Set V) (hc : IsCompact A) (hsub : A ⊆ B) (hvol : volume.real B/4 ≤ volume.real A)
    (hphase : ∀ y ∈ A, 1/4 ≤ s*sin (k*‖y‖)) (φ : V → ℂ) (hφ : ∀ x, ‖x‖ < 1 → φ x = 1)
    (est : ∀ f : V → ℂ, MemLp f 2 volume →
      eLpNorm (fun x => T φ k f x * T φ k f x) 2 volume ≤
        ENNReal.ofReal (C / (k^(1/2:ℝ) * k^(3/2:ℝ))) *
          eLpNorm f 2 volume * eLpNorm f 2 volume) :
    (volume.real B/4)^2 * (π*4/3) * k ≤ (64*C)^2 * 512 := by
  classical
  let v := volume.real A
  let t := 1/(8*k)
  let O : Set V := ball 0 t
  let f := A.indicator (fun _ => (s:ℂ))
  have hkpos : 0 < k := by linarith
  have hv : 0 < v := lt_of_lt_of_le (div_pos Bpos (by norm_num)) hvol
  have ht : 0 < t := by dsimp [t]; positivity
  have hf : MemLp f 2 volume := memLp_indicator_const _ hc.measurableSet _ (Or.inr hc.measure_lt_top.ne)
  have low : eLpNorm (O.indicator fun _ => (v/8)^2) 2 volume ≤
      eLpNorm (fun x => T φ k f x * T φ k f x) 2 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, ← sq]
      exact pow_le_pow_left₀ (by positivity) (kernel_bound hk hs hc hsub hphase hφ hx) 2
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have h := low.trans (est f hf)
  have hr := ENNReal.toReal_mono (by finiteness [hf.eLpNorm_ne_top]) h
  have hexp : k^(1/2:ℝ)*k^(3/2:ℝ)=k^2 := by
    rw [← Real.rpow_add hkpos, show (1/2:ℝ)+3/2=2 by norm_num, Real.rpow_two]
  have hfval : (eLpNorm f 2 volume).toReal = √v := by
    rw [real_norm_indicator _ hc.measurableSet]
    simp [v, hs, Real.norm_eq_abs]
  rw [real_norm_indicator _ measurableSet_ball, hexp, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), hfval, mul_assoc, Real.mul_self_sqrt hv.le,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hr
  have hl : v * √(volume.real O) ≤ 64*C/k^2 := by
    apply (mul_le_mul_iff_right₀ hv).mp
    change (v/8)^2 * √(volume.real O) ≤ C / k^2 * v at hr
    calc v * (v * √(volume.real O)) = 64 * ((v/8)^2 * √(volume.real O)) := by ring
         _ ≤ 64*(C/k^2*v) := by gcongr
         _ = _ := by ring
  have hl' := (le_div_iff₀ (sq_pos_of_pos hkpos)).mp hl
  have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ v * √(volume.real O) * k^2)
    (by positivity : 0 ≤ 64*C)).mpr hl'
  rw [mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg] at hsquare
  have ho : volume.real O = t^3*(π*4/3) := by
    simp [O, measureReal_def, EuclideanSpace.volume_ball_fin_three, ht.le, ENNReal.toReal_ofReal,
      show 0 ≤ π*4/3 by positivity]
  rw [ho] at hsquare
  have hvk : v^2*(π*4/3)*k ≤ (64*C)^2*512 := by
    have ident : v^2 * (t^3*(π*4/3)) * (k^2)^2 = v^2*(π*4/3)*k/512 := by
      dsimp [t]
      field_simp
      ring
    rw [ident, div_le_iff₀ (by norm_num)] at hsquare
    exact hsquare
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hvol 2) (by positivity)) hkpos.le).trans hvk
end Oscillation

open Oscillation OMA.S_mo_167633 Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_167633.main := by
  intro proposed
  let bump : ContDiffBump (0 : V) := ⟨1,2,by norm_num,by norm_num⟩
  let φ (x : V) : ℂ := bump x
  have smooth (n : ℕ) : ContDiff ℝ n φ :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have support : HasCompactSupport φ := bump.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have one (x : V) (hx : ‖x‖ < 1) : φ x = 1 := by
    have h := bump.one_of_mem_closedBall (x := x) (by simpa [bump, Metric.mem_closedBall] using hx.le)
    change ((bump x : ℝ) : ℂ) = 1
    rw [h, Complex.ofReal_one]
  obtain ⟨C, hC, est⟩ := proposed φ smooth support one
  let L := (volume.real B/4)^2*(π*4/3)
  have hL : 0 < L := by dsimp [L]; positivity [Bpos, pi_pos]
  let N := max 1 ((64*C)^2*512/L + 1)
  obtain ⟨k,s,A,hk,hs,hc,hsub,hvol,hphase⟩ := choose_patch N
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have bound := frequency_bound k s C hk1 hs hC A hc hsub hvol hphase φ one
    (fun f hf => est k k hk1 le_rfl f f hf hf)
  have hN : (64*C)^2*512/L < k := by linarith [(le_max_right 1 ((64*C)^2*512/L+1)).trans hk]
  have hlt := (div_lt_iff₀ hL).mp hN
  change L*k ≤ _ at bound
  linarith only [hlt, mul_comm L k, bound]
