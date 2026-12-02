import OMAStatements.S_mo_223492

/-!
Source: https://mathoverflow.net/questions/223492
Credit: @Aryan-Poonacha
The question proposes nonexistence. The proof compares the expectation
of the same past observable under the two prescribed tilted laws.
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_223492
open scoped ENNReal NNReal BigOperators Interval

namespace GaussianTiltProof

private noncomputable def v (s : ℝ≥0) := (1 - Real.exp (-2 * (s : ℝ))) / 2

private theorem v_nonneg (s : ℝ≥0) : 0 ≤ v s := by
  have := s.coe_nonneg
  have h := Real.exp_le_one_iff.mpr (by linarith : -2 * (s : ℝ) ≤ 0)
  dsimp [v]; linarith

private theorem kcov (s t : ℝ≥0) (hst : s ≤ t) :
    kernelInner s t 0 1 0 1 = Real.exp ((s : ℝ) - t) * v s := by
  have hs : (s : ℝ) ≤ t := hst
  let F (x : ℝ) := Real.exp (x - s + (x - t)) / 2
  have hd (x : ℝ) : HasDerivAt F (Real.exp (x - s) * Real.exp (x - t)) x := by
    have hh := ((((hasDerivAt_id x).sub_const (s : ℝ)).add
      ((hasDerivAt_id x).sub_const (t : ℝ))).exp).div_const 2
    convert! hh using 1
    simp [Real.exp_add]
    ring
  simp only [kernelInner, zero_add, one_mul, min_eq_left hs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (x-s) * Real.exp (x-t))).intervalIntegrable _ _)]
  simp only [F, sub_self, zero_add, zero_sub, v]
  have he : Real.exp (-(s : ℝ) + -t) =
      Real.exp ((s : ℝ) - t) * Real.exp (-2*(s : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  ring

private theorem ksymm (s t : ℝ≥0) : kernelInner s t 0 1 0 1 = kernelInner t s 0 1 0 1 := by
  simp only [kernelInner, min_comm (s : ℝ) (t : ℝ), mul_comm]

end GaussianTiltProof

open GaussianTiltProof

theorem OMA.solution : type_of% @OMA.S_mo_223492.main := by
  intro Ω m P _ W X hW hX _ hlaw
  rintro ⟨R, _, hR⟩
  let c (t : ℝ≥0) := v t / 2
  let D (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal (Real.exp (X t ω - c t))
  have hm (t : ℝ≥0) : Measurable (D t) := by dsimp [D]; fun_prop
  have hmap (t : ℝ≥0) (ht : 1 ≤ t) :
      (R 1).map (X 1) = (P.withDensity (D t)).map (X 1) := by
    ext A hA
    rw [Measure.map_apply (hX 1) hA, Measure.map_apply (hX 1) hA,
      withDensity_apply _ ((hX 1) hA)]
    have hp : MeasurableSet[⨆ s : Set.Iic t, MeasurableSpace.comap (X s.1) (borel ℝ)] (X 1 ⁻¹' A) := by
      apply (le_iSup (fun s : Set.Iic t => MeasurableSpace.comap (X s.1) (borel ℝ)) ⟨1,ht⟩)
      exact ⟨A,hA,rfl⟩
    have he := hR 1 t (zero_lt_one.trans_le ht) _ hp
    simpa [D,c,v, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using he
  have hmoment (t : ℝ≥0) (ht : 1 ≤ t) :
      (∫ ω, Real.exp (X 1 ω) ∂(R 1)) =
        Real.exp (v 1 / 2 + Real.exp (1 - (t : ℝ)) * v 1) := by
    let b := v 1 + Real.exp (1 - (t : ℝ)) * v 1 + (Real.exp (1 - (t : ℝ)) * v 1 + v t)
    have hb : 0 ≤ b := by
      dsimp [b]
      have h1 := v_nonneg 1
      have ht' := v_nonneg t
      positivity
    have hl : P.map (fun ω => X 1 ω + X t ω) = gaussianReal 0 (Real.toNNReal b) := by
      have h := hlaw 2 ![1,t] (fun _ => 0) (fun _ => 1)
      simpa [Fin.sum_univ_two, b, ksymm t 1, kcov 1 1 le_rfl, kcov t t le_rfl, kcov 1 t ht] using h
    have mg := mgf_gaussianReal hl 1
    have hI : (∫ ω, Real.exp (X 1 ω + X t ω) ∂P) = Real.exp (b / 2) := by
      simpa [mgf, Real.coe_toNNReal b hb] using mg
    calc
      (∫ ω, Real.exp (X 1 ω) ∂(R 1)) = ∫ x, Real.exp x ∂(R 1).map (X 1) :=
        (integral_map (hX 1).aemeasurable Real.continuous_exp.aestronglyMeasurable).symm
      _ = ∫ ω, Real.exp (X 1 ω) ∂(P.withDensity (D t)) := by
        rw [hmap t ht, integral_map (hX 1).aemeasurable Real.continuous_exp.aestronglyMeasurable]
      _ = ∫ ω, Real.exp (-c t) * Real.exp (X 1 ω + X t ω) ∂P := by
        rw [integral_withDensity_eq_integral_toReal_smul (hm t)
          (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
        apply integral_congr_ae
        filter_upwards with ω
        simp only [D, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
        congr 1; ring
      _ = Real.exp (-c t) * Real.exp (b / 2) := by rw [integral_const_mul, hI]
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [c,b]; ring
  have h := (hmoment 1 le_rfl).symm.trans (hmoment 2 (by norm_num))
  have he := Real.exp_injective h
  norm_num at he
  have hp : 0 < v 1 := by
    norm_num [v]
  have hstrict := mul_lt_of_lt_one_left hp (Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num))
  linarith
