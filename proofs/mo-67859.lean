import OMAStatements.S_mo_67859

namespace OMA.S_mo_67859
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology

private noncomputable def offset (n : ℕ) : ℝ := ((n % 2 : ℕ) : ℝ)
private noncomputable def sums : ℕ → ℝ
  | 0 => 0
  | n+1 => (n+2 : ℝ) * offset n
private noncomputable def coef (j : ℕ) : ℝ := sums (j+1) - sums j
private noncomputable def path (z : ℝ) (j : ℕ) := coef j * z
private noncomputable def mat (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  1 + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

private theorem posMat (n : ℕ) : (mat n).PosDef := by
  apply PosDef.one.add_posSemidef
  simpa using posSemidef_vecMulVec_self_star (fun _ : Fin (n+1) ↦ (1:ℝ))

private theorem thetaPath (n : ℕ) (z : ℝ) :
    theta mat 0 n (path z) = -(offset n * z) := by
  let u (i : Fin (n+1)) := (coef i.val - offset n)*z
  have hs : (∑ i : Fin (n+1), coef i.val) = (n+2 : ℝ)*offset n := by
    rw [Fin.sum_univ_eq_sum_range]
    change (∑ j ∈ Finset.range (n+1), (sums (j+1) - sums j)) = _
    rw [Finset.sum_range_sub]
    simp [sums]
  have hu : (∑ i, u i) = offset n * z := by
    simp only [u, ← Finset.sum_mul, Finset.sum_sub_distrib, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have he : (fun i : Fin (n+1) ↦ path z i.val) = (mat n).mulVec u := by
    funext i
    simp only [mat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    change coef i.val * z = u i + ∑ j, (1:ℝ)*1*u j
    simp only [one_mul, hu, u]
    ring
  let := (posMat n).isUnit.invertible
  have he' := Matrix.inv_mulVec_eq_vec he
  unfold theta
  change (mat n)⁻¹.mulVec _ (0 : Fin (n+1)) = _
  rw [he']
  simp [u, coef, sums, offset]

private theorem noLimit (μ : Measure (ℕ → ℝ))
    (hm : μ = (gaussianReal 0 1).map path) :
    ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n : ℕ ↦ ∫ x, f (theta mat 0 n x) ∂μ) atTop (𝓝 (∫ y, f y ∂ν)) := by
  rintro ⟨ν, hν, h⟩
  have hP : Measurable path := by unfold path; fun_prop
  have hEq : Measure.dirac (0:ℝ) = gaussianReal 0 1 := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g (n : ℕ) := ∫ x, f (theta mat 0 n x) ∂μ
    have hval (n : ℕ) : g n = ∫ z, f (-(offset n*z)) ∂gaussianReal 0 1 := by
      have hθ : Measurable (theta mat 0 n) := by
        unfold theta Matrix.mulVec dotProduct
        fun_prop
      unfold g
      rw [hm, integral_map (f := fun x ↦ f (theta mat 0 n x)) hP.aemeasurable (f.continuous.measurable.comp hθ).aestronglyMeasurable]
      simp_rw [thetaPath]
    have h0 : Tendsto (fun k : ℕ ↦ 2*k) atTop atTop :=
      (show StrictMono (fun k : ℕ ↦ 2*k) by intro a b hab; dsimp; omega).tendsto_atTop
    have h1 : Tendsto (fun k : ℕ ↦ 2*k+1) atTop atTop :=
      (show StrictMono (fun k : ℕ ↦ 2*k+1) by intro a b hab; dsimp; omega).tendsto_atTop
    have he : (fun k : ℕ ↦ g (2*k)) = fun _ ↦ f 0 := by
      funext k; simp [hval, offset]
    have ho : (fun k : ℕ ↦ g (2*k+1)) = fun _ ↦ ∫ z, f z ∂gaussianReal 0 1 := by
      funext k
      rw [hval]
      rw [show offset (2*k+1) = 1 by unfold offset; norm_cast; omega]
      simp only [one_mul]
      have hn := integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ -z)
        (by fun_prop) f.continuous.aestronglyMeasurable
      simpa [gaussianReal_map_neg] using hn.symm
    have e := (h f).comp h0
    have o := (h f).comp h1
    change Tendsto (fun k ↦ g (2*k)) atTop _ at e
    change Tendsto (fun k ↦ g (2*k+1)) atTop _ at o
    rw [he] at e
    rw [ho] at o
    simpa using (tendsto_nhds_unique tendsto_const_nhds e).trans
      (tendsto_nhds_unique o tendsto_const_nhds)
  let := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
  have hz := congrArg (fun m : Measure ℝ ↦ m {0}) hEq
  simp at hz

end OMA.S_mo_67859

open MeasureTheory ProbabilityTheory OMA.S_mo_67859 in
theorem OMA.solution : type_of% @OMA.S_mo_67859.main := by
  have hP : Measurable path := by unfold path; fun_prop
  refine ⟨(gaussianReal 0 1).map path, Measure.isProbabilityMeasure_map hP.aemeasurable,
    ?_, mat, posMat, ?_, 0, noLimit _ rfl⟩
  · intro k v
    let c := ∑ j, v j * coef j.val
    refine ⟨⟨c^2, sq_nonneg _⟩, ?_⟩
    rw [Measure.map_map (by fun_prop) hP]
    have he : ((fun x : ℕ → ℝ ↦ ∑ j, v j * x j.val) ∘ path) = (c * ·) := by
      funext z
      simp [path, c, Finset.sum_mul, mul_assoc]
    rw [he, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    rfl
  · intro k i j
    simp [mat, Matrix.one_apply, Matrix.vecMulVec]
