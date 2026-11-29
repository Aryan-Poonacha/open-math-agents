import OMAStatements.S_mo_411946

open TensorProduct
open scoped TensorProduct

private theorem reducedBaseChange (A : Type) [CommRing A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [IsReduced A] : IsReduced (ℂ ⊗[ℚ] A) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℚ)
  have : IsReduced (A ⊗[ℚ] ℂ) := by
    constructor
    intro z hz
    apply (b.baseChange A).repr.injective
    ext i
    simp only [map_zero, Finsupp.zero_apply]
    change (b.baseChange A).repr z i ∈ (⊥ : Ideal A)
    rw [← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    intro m hm
    have : m.IsMaximal := hm.2
    let := Ideal.Quotient.field m
    let K := A ⧸ m
    have : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
    have : Algebra.FormallyUnramified ℚ K := .of_isSeparable ℚ K
    have : IsReduced (ℂ ⊗[ℚ] K) :=
      Algebra.FormallyUnramified.isReduced_of_field ℂ (ℂ ⊗[ℚ] K)
    let e := Algebra.TensorProduct.comm ℚ K ℂ
    have : IsReduced (K ⊗[ℚ] ℂ) := isReduced_of_injective e e.injective
    let q : A →ₐ[ℚ] K := Ideal.Quotient.mkₐ ℚ m
    let g := Algebra.TensorProduct.map q (AlgHom.id ℚ ℂ)
    have hcoord (w : A ⊗[ℚ] ℂ) :
        q ((b.baseChange A).repr w i) = (b.baseChange K).repr (g w) i := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => simp [g, map_smul]
      | add x y hx hy => simp [map_add, Finsupp.add_apply, hx, hy]
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change q ((b.baseChange A).repr z i) = 0
    rw [hcoord, (hz.map g).eq_zero, map_zero, Finsupp.zero_apply]
  let e := Algebra.TensorProduct.comm ℚ ℂ A
  exact isReduced_of_injective e e.injective

private theorem radicalExtension {n : ℕ} (J : Ideal (MvPolynomial (Fin n) ℚ))
    (hJ : J.IsRadical) : (J.map (MvPolynomial.map (algebraMap ℚ ℂ))).IsRadical := by
  let A := MvPolynomial (Fin n) ℚ
  have : IsReduced (A ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
  have := reducedBaseChange (A ⧸ J)
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) ℚ ℂ
  let r : A →+* ℂ ⊗[ℚ] A := (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ)).toRingHom
  have hf : e.toRingHom.comp r = MvPolynomial.map (algebraMap ℚ ℂ) := by
    apply RingHom.ext
    intro x
    change e (1 ⊗ₜ[ℚ] x) = _
    simp [e]
  let iso := Ideal.quotientEquiv (J.map r) (J.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    e.toRingEquiv (by rw [Ideal.map_map]; exact congrArg (fun f => J.map f) hf.symm)
  let eqv := Algebra.TensorProduct.tensorQuotientEquiv (R := ℚ) ℂ A ℂ J
  apply (Ideal.isRadical_iff_quotient_reduced _).mpr
  exact isReduced_of_injective (eqv.toRingEquiv.trans iso).symm (eqv.toRingEquiv.trans iso).symm.injective

theorem OMA.solution : type_of% @OMA.S_mo_411946.main := by
  rintro n I ⟨J,rfl⟩
  refine ⟨J.radical, le_antisymm ?_ (Ideal.map_radical_le _)⟩
  exact (radicalExtension _ J.radical_isRadical).radical_le_iff.mpr
    (Ideal.map_mono Ideal.le_radical)
