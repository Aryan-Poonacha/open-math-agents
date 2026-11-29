import OMAStatements.S_mo_432348

namespace Moments432348
open MeasureTheory Set Real Filter OMA.S_mo_432348
open scoped Topology

noncomputable def gauss (x : ℝ) := exp (-(x^2)) / sqrt π
noncomputable def wave (x : ℝ) := sin (4*π*x)
noncomputable def law (c x : ℝ) := gauss x * (1+c*wave x)

private theorem ig : Integrable gauss := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).div_const (sqrt π)
  unfold gauss
  simpa using h

private theorem massg : (∫ x, gauss x) = 1 := by
  unfold gauss
  rw [integral_div]
  have h := integral_gaussian (1:ℝ)
  simpa using (show (∫ x : ℝ, exp (-(x^2))) / sqrt π = 1 by
    rw [show (∫ x : ℝ, exp (-(x^2))) = sqrt π by simpa using h]
    exact div_self (sqrt_pos.mpr pi_pos).ne')

private theorem iw : Integrable (fun x => gauss x * wave x) := by
  apply ig.mono' (by unfold gauss wave; fun_prop)
  filter_upwards with x
  have hg : 0 ≤ gauss x := by unfold gauss; positivity
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hg]
  exact mul_le_of_le_one_right hg (abs_sin_le_one _)

private theorem massw : (∫ x : ℝ, gauss x * wave x) = 0 := by
  have e := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => gauss x * wave x)
  simp only [gauss,wave,neg_sq,mul_neg,Real.sin_neg,mul_neg,integral_neg] at e
  unfold gauss wave
  linarith

private theorem shift (c : ℝ) (k : ℕ) (x : ℝ) :
    exp x ^ k * law c x = exp ((k:ℝ)^2/4) * law c (x-k/2) := by
  have w : wave x = wave (x-k/2) := by
    dsimp [wave]
    convert (sin_add_nat_mul_two_pi (4*π*(x-k/2)) k) using 2 <;> ring
  have g : exp x ^ k * gauss x = exp ((k:ℝ)^2/4) * gauss (x-k/2) := by
    simp only [gauss,← exp_nat_mul,← mul_div_assoc,← exp_add]
    congr 2
    ring
  unfold law
  rw [← mul_assoc,g,w,mul_assoc]

private theorem lawFacts (c : ℝ) (hc : c=0 ∨ c=1) :
    density (law c) ∧ ∀ k : ℕ, moments (law c) k = exp ((k:ℝ)^2/4) := by
  have eq : law c = fun x => gauss x + c*(gauss x*wave x) := by funext x; unfold law; ring
  have integ : Integrable (law c) := eq ▸ ig.add (iw.const_mul c)
  have mass : (∫ x, law c x) = 1 := by
    rw [eq,integral_add ig (iw.const_mul c),integral_const_mul,massw,massg]; ring
  refine ⟨⟨Eventually.of_forall (fun x => ?_),mass,fun k => ?_⟩, fun k => ?_⟩
  · apply mul_nonneg (by dsimp [gauss]; positivity)
    rcases hc with rfl|rfl
    · simp
    · simp only [one_mul,wave]; linarith [neg_one_le_sin (4*π*x)]
  · simp_rw [shift]
    exact (integ.comp_sub_right _).const_mul _
  · unfold moments
    simp_rw [shift]
    rw [integral_const_mul,integral_sub_right_eq_self,mass,mul_one]

noncomputable def test (b x : ℝ) := (Ioc 0 b).indicator (fun _ => b⁻¹) x

private theorem testD (b : ℝ) (hb : 0<b) : density (test b) := by
  refine ⟨Eventually.of_forall (fun x => ?_), ?_, fun k => ?_⟩
  · by_cases hx : x ∈ Ioc 0 b <;> simp [test,hx,hb.le]
  · simp [test,integral_indicator measurableSet_Ioc,Real.volume_Ioc, hb.le, hb.ne']
  · have eq : (fun x => exp x ^ k * test b x) = (Ioc 0 b).indicator (fun x => exp x ^ k * b⁻¹) := by
      funext x; by_cases h : x ∈ Ioc 0 b <;> simp [test,h]
    rw [eq, integrable_indicator_iff measurableSet_Ioc]
    exact (show Continuous (fun x : ℝ => exp x ^ k * b⁻¹) by fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

noncomputable def tail (g : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi x, g y
private theorem primitive (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..y, f x) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem tailD {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g) (x : ℝ) :
    HasDerivAt (tail g) (-g x) x := by
  have e : tail g = fun b => tail g 0 - ∫ y in (0:ℝ)..b, g y := by
    funext b
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a:=0) (b:=b) hi.integrableOn hi.integrableOn
    unfold tail
    linarith
  rw [e]
  simpa using (primitive g hc x).const_sub (tail g 0)

private theorem tested (b : ℝ) (hb : 0 < b) (g : ℝ → ℝ) :
    total (test b) g = b⁻¹ * ∫ x in (0:ℝ)..b, exp x * tail g x := by
  unfold total
  have e : (fun x => exp x * test b x * (∫ y in Ioi x, g y)) =
      (Ioc 0 b).indicator (fun x => b⁻¹ * (exp x * tail g x)) := by
    funext x; by_cases h : x ∈ Ioc 0 b <;> simp [test,tail,h,mul_left_comm,mul_assoc]
  rw [e,integral_indicator measurableSet_Ioc,integral_const_mul,intervalIntegral.integral_of_le hb.le]

end Moments432348

open MeasureTheory Set Real Filter Moments432348 OMA.S_mo_432348 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_432348.main := by
  rintro ⟨F,hF⟩
  have h0 := lawFacts 0 (Or.inl rfl)
  have h1 := lawFacts 1 (Or.inr rfl)
  have mom : moments (law 0) = moments (law 1) := funext fun k => (h0.2 k).trans (h1.2 k).symm
  have cg (c : ℝ) : Continuous (law c) := by unfold law gauss wave; fun_prop
  have ig' (c : ℝ) (h : density (law c)) : Integrable (law c) := by simpa using h.2.2 0
  have pr (b : ℝ) (hb : 0<b) :
      (∫ x in (0:ℝ)..b, exp x * tail (law 0) x) = ∫ x in (0:ℝ)..b, exp x * tail (law 1) x := by
    have eq := (hF _ _ (testD b hb) h0.1).trans ((mom ▸ (hF _ _ (testD b hb) h1.1)).symm)
    rw [tested _ hb, tested _ hb] at eq
    exact mul_left_cancel₀ (inv_ne_zero hb.ne') eq
  have cont (c : ℝ) (h : density (law c)) : Continuous (fun x => exp x * tail (law c) x) :=
    continuous_exp.mul (continuous_iff_continuousAt.mpr (fun x => (tailD (cg c) (ig' c h) x).continuousAt))
  have tails (b : ℝ) (hb : 0<b) : tail (law 0) b = tail (law 1) b := by
    have eq := (primitive _ (cont 0 h0.1) b).congr_of_eventuallyEq
      ((eventually_gt_nhds hb).mono (fun y hy => (pr y hy).symm))
    exact mul_left_cancel₀ (exp_pos b).ne' (eq.unique (primitive _ (cont 1 h1.1) b))
  have h := (tailD (cg 0) (ig' 0 h0.1) (1/8)).congr_of_eventuallyEq
    ((eventually_gt_nhds (by norm_num : (0:ℝ)<1/8)).mono (fun y hy => (tails y hy).symm))
  have eq := h.unique (tailD (cg 1) (ig' 1 h1.1) _)
  have w : wave (1/8) = 1 := by unfold wave; convert sin_pi_div_two using 2; ring
  have pos : 0 < gauss (1/8) := by unfold gauss; positivity
  simp only [law,w,zero_mul,add_zero,one_mul] at eq
  linarith
