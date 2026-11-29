import OMAStatements.S_mo_270401

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h 1 1 rfl
  let f := algebraMap ℚ ℝ
  let I : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {MvPolynomial.map f r}
  let J : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {MvPolynomial.map f (1*1)}
  have hJ : J = ⊤ := by simp [J]
  have hsub : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸ J) := by rw [hJ]; infer_instance
  have hone : (1 : MvPolynomial (Fin 2) ℝ ⧸ I) = 0 :=
    e.injective (Subsingleton.elim _ _)
  have hI : I = ⊤ := (Ideal.eq_top_iff_one I).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I 1 = 0 from hone))
  have hunit := Ideal.span_singleton_eq_top.mp hI
  obtain ⟨v, hv, eqv⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
  have coeff_eq : f (r.coeff 0) = v := by
    simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff 0) eqv
  have hrC : r = C (r.coeff 0) := by
    apply MvPolynomial.map_injective f f.injective
    simpa [coeff_eq] using eqv
  apply hr.not_isUnit
  rw [hrC]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro he
  exact hv.ne_zero (by simpa [he] using coeff_eq.symm)
