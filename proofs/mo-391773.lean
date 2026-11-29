import OMAStatements.S_mo_391773

open OMA.S_mo_391773
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_391773.main := by
  intro k _ n m hm _ _
  let K := AlgebraicClosure k
  let R := Poly k n
  let B := BasePoly k n
  let ι : R →+* B := (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom
  let J := m.map ι
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K R K m
  let := Ideal.Quotient.field m
  let : Algebra.FormallyUnramified k (R ⧸ m) :=
    Algebra.FormallyUnramified.of_isSeparable k (R ⧸ m)
  let : IsReduced (K ⊗[k] (R ⧸ m)) :=
    Algebra.FormallyUnramified.isReduced_of_field K _
  have hred : IsReduced (B ⧸ J) := isReduced_of_injective e.symm.toRingHom e.symm.injective
  have hrad := (Ideal.isRadical_iff_quotient_reduced J).mpr hred
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have heq : J = overIdeal k n m := by
    calc J = J.jacobson := hrad.radical.symm.trans J.radical_eq_jacobson
         _ = _ := by
           unfold Ideal.jacobson overIdeal
           apply congrArg sInf
           ext M
           change (m.map ι ≤ M ∧ M.IsMaximal) ↔ M.IsMaximal ∧ M.comap ι = m
           rw [Ideal.map_le_iff_le_comap]
           constructor
           · rintro ⟨h, hM⟩
             exact ⟨hM, (hm.eq_of_le (Ideal.comap_ne_top ι hM.ne_top) h).symm⟩
           · rintro ⟨hM,h⟩
             exact ⟨h.ge,hM⟩
  refine ⟨e.trans (Ideal.quotientEquivAlgOfEq K heq), fun a f => ?_⟩
  exact Ideal.quotientEquivAlgOfEq_mk K heq (a ⊗ₜ[k] f)
