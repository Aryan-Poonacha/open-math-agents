import OMAStatements.S_mo_430662

namespace SequenceExample

open Set Filter WeakDual
open scoped Topology

private abbrev K := OnePoint ℕ
private abbrev B := C(K, ℂ)

private noncomputable def t : B :=
  OnePoint.continuousMapMkNat (fun n => 1 / ((n : ℂ) + 1)) 0
    tendsto_one_div_add_atTop_nhds_zero_nat

private lemma t_norm : ‖t‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro x
  induction x using OnePoint.rec with
  | infty => change ‖(0 : ℂ)‖ ≤ 1; simp
  | coe n =>
    change ‖1 / ((n : ℂ) + 1)‖ ≤ 1
    rw [← Nat.cast_succ, norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)

private abbrev A := QuadraticAlgebra B 0 t
private noncomputable abbrev U : A := QuadraticAlgebra.omega

private noncomputable def coords : A ≃+ WithLp 1 (B × B) :=
  (show A ≃+ B × B from
    { QuadraticAlgebra.equivProd 0 t with map_add' := fun _ _ => rfl }).trans
    (WithLp.linearEquiv 1 ℂ (B × B)).symm.toAddEquiv

private noncomputable abbrev normGroup : NormedAddCommGroup A :=
  NormedAddCommGroup.induced A _ coords coords.injective

private lemma norm_formula (x : A) :
    letI := normGroup
    ‖x‖ = ‖x.re‖ + ‖x.im‖ := by
  let _ := normGroup
  change ‖coords x‖ = ‖(coords x).fst‖ + ‖(coords x).snd‖
  simpa only [ENNReal.toReal_one, div_one, Real.rpow_one] using
    (WithLp.prod_norm_eq_add (by simp : 0 < (1 : ENNReal).toReal) (coords x))

private noncomputable abbrev normRing : NormedCommRing A := by
  letI := normGroup
  exact { (inferInstance : CommRing A), normGroup with
    norm_mul_le := fun x y => by
      rw [norm_formula, norm_formula, norm_formula]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      have h1 := norm_add_le (x.re * y.im + x.im * y.re) (t * x.im * y.im)
      have h2 := norm_add_le (x.re * y.im) (x.im * y.re)
      have h3 : ‖t * x.im * y.im‖ ≤ ‖x.im‖ * ‖y.im‖ := calc
        _ ≤ (‖t‖ * ‖x.im‖) * ‖y.im‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right t_norm (norm_nonneg x.im)) (norm_nonneg y.im)
      nlinarith [norm_mul_le x.re y.re, norm_mul_le x.re y.im, norm_mul_le x.im y.re] }

private noncomputable abbrev normAlg :
    letI := normRing
    NormedAlgebra ℂ A := by
  letI := normRing
  exact { (inferInstance : Algebra ℂ A) with
    norm_smul_le := fun r x => by simp [norm_formula, norm_smul, mul_add] }

private theorem complete :
    letI := normRing
    CompleteSpace A := by
  let _ := normRing
  have h : Isometry coords := AddMonoidHomClass.isometry_of_norm coords (fun _ => rfl)
  exact (completeSpace_iff_isComplete_range h.isUniformInducing).2
    (coords.surjective.range_eq ▸ isComplete_univ)

private noncomputable def evaluation (x : K) (z : ℂ) (h : z * z = t x * z) : A →ₐ[ℂ] ℂ where
  toFun a := a.re x + a.im x * z
  map_zero' := by simp
  map_one' := by change (1 : ℂ) + 0 * z = 1; ring
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      ContinuousMap.mul_apply, ContinuousMap.add_apply]
    linear_combination -a.im x * b.im x * h
  commutes' r := by change r + 0 * z = r; ring

private noncomputable def branch (p : K × Bool) : A →ₐ[ℂ] ℂ :=
  if p.2 then evaluation p.1 (t p.1) rfl else evaluation p.1 0 (by simp)

private lemma branch_surjective : Function.Surjective branch := by
  intro χ
  let ι := IsScalarTower.toAlgHom ℂ B A
  let restr := χ.comp ι
  obtain ⟨x, hx⟩ := (CharacterSpace.continuousMapEval_bijective K ℂ).2
    (CharacterSpace.equivAlgHom.symm restr)
  have heval (p : B) : χ (algebraMap B A p) = p x :=
    (congrArg (fun e : characterSpace ℂ B => e p) hx).symm
  have hquad : χ U * χ U = t x * χ U := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_zero, zero_add, map_mul, heval]
  have hcases : χ U = 0 ∨ χ U = t x := by
    have hprod : χ U * (χ U - t x) = 0 := by linear_combination hquad
    simpa only [mul_eq_zero, sub_eq_zero] using hprod
  have expand (p : A) : χ p = p.re x + p.im x * χ U := by
    obtain ⟨a,b⟩ := p
    change χ (⟨a,b⟩ : A) = a x + b x * χ U
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_mul,
      heval, heval]
  rcases hcases with hzero | ht
  · refine ⟨(x, false), AlgHom.ext fun a => ?_⟩
    change a.re x + a.im x * 0 = χ a
    rw [expand a, hzero]
  · refine ⟨(x, true), AlgHom.ext fun a => ?_⟩
    change a.re x + a.im x * t x = χ a
    rw [expand a, ht]

private lemma separates (a : A) (h : ∀ χ : A →ₐ[ℂ] ℂ, χ a = 0) : a = 0 := by
  have hp (x : K) : a.re x = 0 := by
    have h0 := h (branch (x, false))
    change a.re x + a.im x * 0 = 0 at h0
    simpa using h0
  have hn (n : ℕ) : a.im (n : K) = 0 := by
    have h1 := h (branch ((n : K), true))
    change a.re (n : K) + a.im (n : K) * (1 / ((n : ℂ) + 1)) = 0 at h1
    rw [hp, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by rw [← Nat.cast_succ]; exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
  have hinf : a.im OnePoint.infty = 0 := by
    have hlim := (OnePoint.continuous_iff_from_nat _).1 a.im.continuous
    simp only [hn] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  apply QuadraticAlgebra.ext
  · exact ContinuousMap.ext hp
  · apply ContinuousMap.ext
    intro x
    induction x using OnePoint.rec with
    | infty => exact hinf
    | coe n => exact hn n


end SequenceExample

open SequenceExample WeakDual

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430662.main) := by
  intro H
  let _ := normRing
  let _ := normAlg
  let _ := complete
  have hs (a : A) (ha : ∀ χ : characterSpace ℂ A, χ a = 0) : a = 0 :=
    separates a fun f => ha (CharacterSpace.equivAlgHom.symm f)
  let _ : Countable K := inferInstanceAs (Countable (Option ℕ))
  let _ : Countable (A →ₐ[ℂ] ℂ) := Function.Surjective.countable branch_surjective
  let _ : Countable (characterSpace ℂ A) := CharacterSpace.equivAlgHom.injective.countable
  have hb : TopologicalSpace.IsTopologicalBasis {V : Set (characterSpace ℂ A) | IsClopen V} :=
    CompletelyRegularSpace.isTopologicalBasis_clopens_of_cardinalMk_lt_continuum
      ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨a,b,ha,hb',hprod,hdis⟩ := H A hs hb U U (1/2) (by norm_num)
  have nonzero (x : A) (hx : ‖U - x‖ < 1/2) : x.im OnePoint.infty ≠ 0 := by
    intro hx0
    have hnorm := (U - x).im.norm_coe_le_norm OnePoint.infty
    change ‖(1 : ℂ) - x.im OnePoint.infty‖ ≤ _ at hnorm
    rw [hx0, sub_zero, norm_one] at hnorm
    rw [norm_formula] at hx
    linarith [norm_nonneg (U - x).re]
  have r := congrArg (fun x : A => x.re OnePoint.infty) hprod
  have i := congrArg (fun x : A => x.im OnePoint.infty) hprod
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_re,
    QuadraticAlgebra.omega_im, zero_mul, zero_add, add_zero, mul_zero, mul_one,
    ContinuousMap.zero_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply,
    show t OnePoint.infty = 0 from rfl] at r i
  have hboth : a.re OnePoint.infty = 0 ∧ b.re OnePoint.infty = 0 := by
    rcases mul_eq_zero.mp r.symm with h | h
    · rw [h, zero_mul, zero_add] at i
      exact ⟨h, (mul_eq_zero.mp i.symm).resolve_left (nonzero a ha)⟩
    · rw [h, mul_zero, add_zero] at i
      exact ⟨(mul_eq_zero.mp i.symm).resolve_right (nonzero b hb'), h⟩
  have hbad := hdis (CharacterSpace.equivAlgHom.symm (branch (OnePoint.infty, false)))
  change a.re OnePoint.infty + a.im OnePoint.infty * 0 ≠ 0 ∨
    b.re OnePoint.infty + b.im OnePoint.infty * 0 ≠ 0 at hbad
  simp [hboth.1, hboth.2] at hbad
