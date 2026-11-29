import OMAStatements.S_mo_336242

/-!
Proof for mo-336242. For two solutions P and Q put delta(B) = P(B) - Q(B). The mixture equation
gives (1 - alpha) delta(B) = - alpha delta(f^{-1} B) for every Borel set B. If alpha < 1/2 this
bounds |delta(B)| by c |delta(f^{-1} B)| with c = alpha / (1 - alpha) < 1. If alpha > 1/2, apply
it to the image f(B), which is Borel because f is an injective Borel map (Lusin-Souslin), to get
|delta(B)| <= c |delta(f(B))| with c = (1 - alpha) / alpha < 1. Since |delta| <= 1, iterating
gives |delta(B)| <= c^n for all n, so delta = 0.
-/

open MeasureTheory Filter Topology

theorem OMA.mo336242_zero {X : Type*} (S : Set X → Prop) (δ : Set X → ℝ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hb : ∀ B, S B → |δ B| ≤ 1)
    (hstep : ∀ B, S B → ∃ B', S B' ∧ |δ B| ≤ c * |δ B'|) : ∀ B, S B → δ B = 0 := by
  have hpow : ∀ n : ℕ, ∀ B, S B → |δ B| ≤ c ^ n := by
    intro n
    induction n with
    | zero =>
      intro B hB
      simpa using hb B hB
    | succ n ih =>
      intro B hB
      obtain ⟨B', hB', hle⟩ := hstep B hB
      calc |δ B| ≤ c * |δ B'| := hle
        _ ≤ c * c ^ n := mul_le_mul_of_nonneg_left (ih B' hB') hc0
        _ = c ^ (n + 1) := by ring
  intro B hB
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have h0 : |δ B| ≤ 0 := ge_of_tendsto' hlim fun n => hpow n B hB
  exact abs_nonpos_iff.mp h0

theorem OMA.solution : type_of% @OMA.S_mo_336242.main := by
  intro d α hα hne f hf P Q hP hQ hPeq hQeq
  have hemb := hf.measurableEmbedding f.injective
  have t1 : ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ → ∀ A C : Set (Fin d → ℝ),
      (ENNReal.ofReal (1 - α) * μ A + ENNReal.ofReal α * μ C).toReal =
        (1 - α) * (μ A).toReal + α * (μ C).toReal := by
    intro μ hμ A C
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hα.2]),
      ENNReal.toReal_ofReal hα.1]
  have key : ∀ B : Set (Fin d → ℝ), MeasurableSet B →
      (1 - α) * ((P B).toReal - (Q B).toReal) =
        -(α * ((P (f ⁻¹' B)).toReal - (Q (f ⁻¹' B)).toReal)) := by
    intro B hB
    have h1 := congrArg (fun μ : Measure (Fin d → ℝ) => (μ B).toReal) (hPeq.trans hQeq.symm)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hB] at h1
    rw [t1 P hP, t1 Q hQ] at h1
    linarith
  have hbound : ∀ B : Set (Fin d → ℝ), MeasurableSet B → |(P B).toReal - (Q B).toReal| ≤ 1 := by
    intro B _
    have h1 : (P B).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := B))
      simpa using h
    have h2 : (Q B).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := B))
      simpa using h
    have h3 : 0 ≤ (P B).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (Q B).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hzero : ∀ B : Set (Fin d → ℝ), MeasurableSet B → (P B).toReal - (Q B).toReal = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1α : 0 < 1 - α := by linarith
      refine OMA.mo336242_zero MeasurableSet (fun B => (P B).toReal - (Q B).toReal) (α / (1 - α))
        (div_nonneg hα.1 h1α.le) ((div_lt_one h1α).mpr (by linarith)) hbound fun B hB => ?_
      refine ⟨f ⁻¹' B, hf hB, ?_⟩
      have h := congrArg abs (key B hB)
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg h1α.le, abs_of_nonneg hα.1] at h
      show |(P B).toReal - (Q B).toReal| ≤
        α / (1 - α) * |(P (f ⁻¹' B)).toReal - (Q (f ⁻¹' B)).toReal|
      rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
      linarith
    · have hα0 : 0 < α := by linarith
      refine OMA.mo336242_zero MeasurableSet (fun B => (P B).toReal - (Q B).toReal) ((1 - α) / α)
        (div_nonneg (by linarith [hα.2]) hα0.le) ((div_lt_one hα0).mpr (by linarith)) hbound
        fun B hB => ?_
      refine ⟨f '' B, hemb.measurableSet_image' hB, ?_⟩
      have h := congrArg abs (key (f '' B) (hemb.measurableSet_image' hB))
      rw [Set.preimage_image_eq B f.injective, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (by linarith [hα.2] : (0 : ℝ) ≤ 1 - α), abs_of_nonneg hα0.le] at h
      show |(P B).toReal - (Q B).toReal| ≤
        (1 - α) / α * |(P (f '' B)).toReal - (Q (f '' B)).toReal|
      rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
      linarith
  refine Measure.ext fun B hB => ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P B) (measure_ne_top Q B)).mp
    (sub_eq_zero.mp (hzero B hB))
