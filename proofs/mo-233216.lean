import OMAStatements.S_mo_233216
open Set MeasureTheory Metric OMA.S_mo_233216
open scoped ENNReal

namespace ThresholdExample

abbrev E := ℂ × ℝ

noncomputable abbrev μ : Measure E := (volume : Measure ℂ).prod (volume : Measure ℝ)

noncomputable def linearChart : E ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.re, v.1.im, v.2]
  invFun w := (⟨w 0,w 1⟩,w 2)
  left_inv v := by rcases v with ⟨⟨a,b⟩,c⟩; rfl
  right_inv w := by ext i; fin_cases i <;> rfl
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' a v := by ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

noncomputable def chart := linearChart.toContinuousLinearEquiv

noncomputable def path (t : ℝ) : Form 3 2 :=
  ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + t • MvPolynomial.X 2 ^ 2,
    ((MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2)).add
      (by rw [MvPolynomial.smul_eq_C_mul]; exact MvPolynomial.isHomogeneous_C_mul_X_pow t 2 2)⟩

noncomputable def quad (t : ℝ) (x : E) := ‖x.1‖^2 + t*x.2^2

theorem eval_path (t : ℝ) (x : E) :
    MvPolynomial.eval (chart x) (path t).val = quad t x := by
  unfold quad
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [path, chart, linearChart, pow_two]

theorem path_cont : @Continuous ℝ (Form 3 2) _ (coeffTopology 3 2) path := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous fun t : ℝ => MvPolynomial.coeff d ((path t).val)
  simp only [path, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul]
  fun_prop

theorem at_zero (s : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : E => |quad 0 x| ^ (-s)) (ball 0 r) ↔ s < 1 := by
  have he (x : E) : |quad 0 x|^(-s) = ‖x.1‖^(-2*s) := by
    simp only [quad, zero_mul, add_zero, abs_of_nonneg (sq_nonneg ‖x.1‖)]
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hprod : (volume : Measure E).restrict (ball 0 r) =
      (volume.restrict (ball (0:ℂ) r)).prod (volume.restrict (ball (0:ℝ) r)) := by
    rw [Measure.prod_restrict]
    change (volume.prod volume).restrict (ball ((0:ℂ),(0:ℝ)) r) = _
    rw [ball_prod_same]
  change Integrable _ ((volume : Measure E).restrict (ball 0 r)) ↔ _
  rw [hprod]
  let ν := (volume : Measure ℝ).restrict (ball 0 r)
  have hν : ν ≠ 0 := by
    change volume.restrict (ball (0:ℝ) r) ≠ 0
    rw [Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos volume _ hr).ne'
  have hfin : IsFiniteMeasure ν := ⟨by simpa [ν] using (measure_ball_lt_top (μ:=volume) (x:=(0:ℝ)) (r:=r))⟩
  refine (Integrable.comp_fst_iff (f := fun z : ℂ => ‖z‖^(-2*s)) (μ := volume.restrict (ball (0:ℂ) r)) hν).trans ?_
  change IntegrableOn (fun z : ℂ => (fun a : ℝ => a^(-2*s)) ‖z‖) (ball 0 r) ↔ _
  refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ) (f := fun a : ℝ => a^(-2*s)) (r:=r)).trans ?_
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have he' : EqOn (fun y : ℝ => y*y^(-2*s)) (fun y => y^(1-2*s)) (Ioo 0 r) := by
    intro y hy
    change y * y^(-2*s) = y^(1-2*s)
    rw [show 1-2*s=1+(-2*s) by ring, Real.rpow_add hy.1, Real.rpow_one]
  rw [integrableOn_congr_fun he' measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

theorem zero_lub : IsLUB {s | admissible μ (quad 0) s} 1 := by
  have hz (r : ℝ) : volume (ball (0:E) r ∩ (quad 0) ⁻¹' {0}) = 0 := by
    apply measure_mono_null (t := ({0} : Set ℂ) ×ˢ (univ : Set ℝ))
    · intro x hx
      have hx' : ‖x.1‖^2 = 0 := by simpa [quad] using hx.2
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hx'), mem_univ _⟩
    · change (volume.prod volume) _ = 0
      simp
  have he : {s | admissible μ (quad 0) s} = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨hp,r,hr,_,hi⟩
      exact ⟨hp,(at_zero s hr).mp hi⟩
    · intro hs
      exact ⟨hs.1,1,zero_lt_one,hz 1,(at_zero s zero_lt_one).mpr hs.2⟩
  rw [he]
  exact isLUB_Ioo zero_lt_one

theorem pos_admissible {t : ℝ} (ht : 0 < t) : admissible μ (quad t) (5/4) := by
  let m := min 1 t
  have hm : 0 < m := lt_min zero_lt_one ht
  have hl (x : E) : m*‖x‖^2 ≤ quad t x := by
    change m*(max ‖x.1‖ ‖x.2‖)^2 ≤ ‖x.1‖^2+t*x.2^2
    rcases le_total ‖x.1‖ ‖x.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right 1 t)) (sq_nonneg x.2),
        sq_nonneg ‖x.1‖]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left 1 t)) (sq_nonneg ‖x.1‖),
        mul_nonneg ht.le (sq_nonneg x.2)]
  have hq (x : E) (hx : x ≠ 0) : 0 < quad t x :=
    lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hl x)
  refine ⟨by norm_num,1,zero_lt_one,?_,?_⟩
  · apply measure_mono_null (t := {0})
    · intro x hx
      by_contra h
      exact (hq x h).ne' hx.2
    · exact measure_singleton _
  · apply integrableOn_ball_of_norm_le_rpow (C := m^(-(5/4):ℝ)) (α := (5/2:ℝ))
      (by norm_num [Module.finrank_prod, Complex.finrank_real_complex])
      (by norm_num [Module.finrank_prod, Complex.finrank_real_complex])
    · apply ae_restrict_of_ae
      filter_upwards [μ.ae_ne (0:E)] with x hx
      have hn := norm_pos_iff.mpr hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos (hq _ hx)]
      calc
        _ ≤ (m*‖x‖^2)^(-(5/4):ℝ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hm (sq_pos_of_pos hn)) (hl x) (by norm_num)
        _ = _ := by
          rw [Real.mul_rpow hm.le (sq_nonneg _), ← Real.rpow_natCast_mul hn.le 2]
          norm_num
    · apply Measurable.aestronglyMeasurable
      unfold quad
      fun_prop

end ThresholdExample

open ThresholdExample

theorem OMA.solution : type_of% @OMA.S_mo_233216.main := by
  intro h
  let U := {t : ℝ | IsLUB {s | admissible μ (quad t) s} 1}
  have hopen : IsOpen U := by
    let : TopologicalSpace (Form 3 2) := coeffTopology 3 2
    have ho := (h 3 2 E chart μ).preimage path_cont
    simpa only [Set.preimage_ofPred_eq, eval_path] using ho
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp hopen 0 zero_lub
  have hm : r/2 ∈ ball (0:ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hbad := (hh hm).1 (pos_admissible (show 0 < r/2 by positivity))
  norm_num at hbad
