import OMAStatements.S_mo_135769

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal ComplexConjugate
namespace KernelBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def pair := (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ 1 ∞

private lemma pair_eq (a : Lp 𝕜 1 μ) (b : Lp 𝕜 ∞ μ) :
    pair a b = ∫ y, a y * b y ∂μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing_eq_integral a b

private lemma norming (a : Lp 𝕜 1 μ) :
    ∃ b : Lp 𝕜 ∞ μ, ‖b‖ ≤ 1 ∧ ‖pair a b‖ = ‖a‖ := by
  borelize 𝕜
  let phase (y : X) : 𝕜 := conj (a y) / (‖a y‖ : 𝕜)
  have ha := Lp.stronglyMeasurable a
  have hm : AEStronglyMeasurable phase μ := by
    have h := ha.measurable
    unfold phase
    apply Measurable.aestronglyMeasurable
    exact ((RCLike.continuous_conj.measurable).comp h).div (RCLike.continuous_ofReal.measurable.comp h.norm)
  have hphase (y : X) : ‖phase y‖ ≤ 1 := by
    by_cases h : a y = 0
    · simp [phase,h]
    · simp [phase,norm_div,RCLike.norm_conj, norm_ne_zero_iff.mpr h]
  have hmul (y : X) : a y * phase y = (‖a y‖ : 𝕜) := by
    by_cases h : a y = 0
    · simp [h]
    · have hn : (‖a y‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      dsimp [phase]
      rw [← mul_div_assoc, RCLike.mul_conj]
      field_simp
  have hb := memLp_top_of_bound hm 1 (ae_of_all _ hphase)
  let b := hb.toLp phase
  refine ⟨b,?_,?_⟩
  · rw [Lp.norm_toLp, eLpNorm_exponent_top]
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
      (eLpNormEssSup_le_of_ae_bound (ae_of_all μ hphase))
    simpa using h
  · rw [pair_eq, L1.norm_eq_integral_norm]
    have hi : (∫ y, a y * b y ∂μ) = ∫ y, ((‖a y‖ : ℝ) : 𝕜) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hb.coeFn_toLp] with y hy
      change b y = phase y at hy
      rw [hy,hmul]
    rw [hi,integral_ofReal,RCLike.norm_ofReal,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

private lemma ae_bound (b : Lp 𝕜 ∞ μ) : ∀ᵐ y ∂μ, ‖b y‖ ≤ ‖b‖ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup b μ] with y hy
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hy
  exact_mod_cast (ENNReal.toReal_mono enorm_ne_top hy)

end KernelBound

open KernelBound in
theorem OMA.solution : type_of% @OMA.S_mo_135769.main := by
  intro d 𝕜 _ K T _ hT
  classical
  let X := Fin d → ℝ
  let μ : Measure X := volume
  let A : Type _ := Lp 𝕜 1 μ
  let B : Type _ := Lp 𝕜 ∞ μ
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨a,ha⟩ := exists_dense_seq A
  choose b hb hab using fun n => norming (a n)
  let oneB := (memLp_top_const (μ := μ) (1 : 𝕜)).toLp _
  have hone : oneB =ᵐ[μ] fun _ => (1 : 𝕜) := (memLp_top_const (μ := μ) (1 : 𝕜)).coeFn_toLp
  have rows : ∀ᵐ x ∂μ, Integrable (fun y => K (x,y)) μ := by
    filter_upwards [hT oneB] with x hx
    apply hx.1.congr
    filter_upwards [hone] with y hy
    change oneB y = 1 at hy
    change K (x,y) * oneB y = K (x,y)
    rw [hy,mul_one]
  have tests (n : ℕ) : ∀ᵐ x ∂μ, ‖∫ y, K (x,y) * b n y ∂μ‖ ≤ ‖T‖ := by
    filter_upwards [hT (b n),ae_bound (T (b n))] with x hx hy
    rw [← hx.2]
    exact hy.trans ((T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hb n) (norm_nonneg T)).trans_eq (mul_one _)))
  filter_upwards [rows,ae_all_iff.mpr tests] with x hx htests
  let r : A := hx.toL1 _
  have hr : r =ᵐ[μ] (fun y => K (x,y)) := hx.coeFn_toL1
  have hnorm : ‖r‖ = ∫ y, ‖K (x,y)‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hr.mono fun y hy => congrArg norm hy)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hx, ← hnorm]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  let P : A →L[𝕜] B →L[𝕜] 𝕜 := pair
  have hp : 0 < 1 + ‖P‖ := by positivity
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp ha r ((‖r‖-‖T‖)/(1+‖P‖)) (by positivity)
  have htest : ‖P r (b n)‖ ≤ ‖T‖ := by
    change ‖pair r (b n)‖ ≤ _
    rw [pair_eq]
    convert! htests n using 2
    apply integral_congr_ae
    filter_upwards [hr] with y hy
    exact congrArg (fun z : 𝕜 => z*b n y) hy
  have hdiff : ‖P (a n - r) (b n)‖ ≤ ‖P‖ * ‖a n-r‖ := by
    calc
      _ ≤ ‖P (a n-r)‖ * ‖b n‖ := (P _).le_opNorm _
      _ ≤ ‖P (a n-r)‖ * 1 := mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
      _ ≤ _ := by simpa using P.le_opNorm (a n-r)
  have hab' : ‖P (a n) (b n)‖ = ‖a n‖ := hab n
  rw [map_sub,ContinuousLinearMap.sub_apply] at hdiff
  rw [dist_eq_norm,norm_sub_rev r] at hn
  have hnear := (lt_div_iff₀ hp).mp hn
  have h₁ := norm_sub_norm_le (P (a n) (b n)) (P r (b n))
  have h₂ := norm_sub_norm_le r (a n)
  rw [norm_sub_rev r] at h₂
  linarith [mul_comm ‖a n-r‖ ‖P‖]
