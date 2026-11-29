import OMAStatements.S_mo_443589

namespace SyzygyPresentation

open Set MvPolynomial

private theorem syzygy_kernel {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] (v : ι → M) (hv : Submodule.span R (range v) = ⊤)
    (G : Set (ι → R)) (hG : Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v)) :
    let φ := MvPolynomial.aeval (fun i => SymmetricAlgebra.ι R M (v i))
    RingHom.ker φ.toRingHom =
      Ideal.span ((Fintype.linearCombination R (fun i : ι => (X i : MvPolynomial ι R))) '' G) := by
  classical
  intro φ
  let α := Fintype.linearCombination R v
  let L := Fintype.linearCombination R (fun i : ι => (X i : MvPolynomial ι R))
  let J := Ideal.span (L '' G)
  let q := Ideal.Quotient.mkₐ R J
  have hα : Function.Surjective α := (span_range_eq_top_iff_surjective_fintypeLinearCombination ..).1 hv
  have hval (c : ι → R) : φ (L c) = SymmetricAlgebra.ι R M (α c) := by
    simp [φ, L, α, Fintype.linearCombination_apply, map_smul]
  have hk : LinearMap.ker α ≤ LinearMap.ker (q.toLinearMap.comp L) := by
    rw [show LinearMap.ker α = Submodule.span R G from hG.symm, Submodule.span_le]
    intro c hc
    change Ideal.Quotient.mk J (L c) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, hc, rfl⟩)
  let b := ((LinearMap.ker α).liftQ (q.toLinearMap.comp L) hk).comp
    (α.quotKerEquivOfSurjective hα).symm.toLinearMap
  have hb (c : ι → R) : b (α c) = q (L c) := by
    simp [b, LinearMap.quotKerEquivOfSurjective_symm_apply]
  have hbX (i : ι) : b (v i) = q (X i) := by
    simpa [α, L, Fintype.linearCombination_apply_single] using hb (Pi.single i 1)
  let ψ := SymmetricAlgebra.lift b
  have hcomp : ψ.comp φ = q := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [ψ, φ, SymmetricAlgebra.lift_ι_apply] using hbX i
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← hcomp, AlgHom.comp_apply, show φ p = 0 from hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨c, hc, rfl⟩
    change φ (L c) = 0
    have hc' : c ∈ LinearMap.ker α := by
      rw [show LinearMap.ker α = Submodule.span R G from hG.symm]
      exact Submodule.subset_span hc
    change α c = 0 at hc'
    rw [hval, hc', map_zero]

private lemma generators_span {R ι : Type*} [CommRing R] (m : ι → R) :
    let I := Ideal.span (Set.range m)
    let v := fun i => (⟨m i, Ideal.subset_span (Set.mem_range_self i)⟩ : I)
    Submodule.span R (Set.range v) = ⊤ := by
  intro I v
  have he : Set.range v = (Subtype.val : I → R) ⁻¹' (Set.range m) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  rw [he]
  exact Submodule.span_span_coe_preimage

end SyzygyPresentation

open SyzygyPresentation

theorem OMA.solution : type_of% @OMA.S_mo_443589.main := by
  intro k _ n t B _ d R m I v G hG
  exact syzygy_kernel v (generators_span m) G hG
