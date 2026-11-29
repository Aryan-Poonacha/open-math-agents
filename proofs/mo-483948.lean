import OMAStatements.S_mo_483948

open CategoryTheory HomologicalComplex

private theorem reducedExact {R : Type*} [CommRing R] (x : R)
    {M N L K : ModuleCat R} (f : M ⟶ N) (g : N ⟶ L) (h : L ⟶ K)
    (e₁ : Function.Exact f.hom g.hom) (e₂ : Function.Exact g.hom h.hom)
    (reg : IsSMulRegular K x) :
    Function.Exact ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {x}))).map f)
      ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {x}))).map g) := by
  have red := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last e₁ e₂ reg
  exact (Function.Exact.iff_of_ladder_linearEquiv
    (QuotSMulTop.equivQuotTensor_naturality x f.hom).symm
    (QuotSMulTop.equivQuotTensor_naturality x g.hom).symm).mpr red

theorem OMA.solution : type_of% @OMA.S_mo_483948.main := by
  intro R A _ _ _ x hR hA P
  let T := ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {x}))
  have : T.IsLeftAdjoint := by dsimp [T]; infer_instance
  have : T.PreservesZeroMorphisms := by dsimp [T]; infer_instance
  change QuasiIso ((T.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π)
  have pexact (n : ℕ) : Function.Exact (P.complex.d (n+2) (n+1)).hom
      (P.complex.d (n+1) n).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ n)
  have aexact : Function.Exact (P.complex.d 1 0).hom (P.π.f 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀
  have hepi : Epi (P.π.f 0) := Limits.epi_of_isColimit_cofork P.isColimitCokernelCofork
  constructor
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · exact ⟨P.exact₀.map_of_epi_of_preservesCokernel T hepi (by infer_instance), by
        change Epi (T.map (P.π.f 0))
        infer_instance⟩
    · change T.map (P.complex.d 0 0) = 0
      simp
    · change T.map (((ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R A)).d 1 0) = 0
      exact T.map_zero _ _
    · change T.map (((ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R A)).d 0 0) = 0
      exact T.map_zero _ _
  | succ n =>
    apply (quasiIsoAt_iff_exactAt' _ _ ?_).2
    · rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
      apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      cases n with
      | zero =>
        exact reducedExact x _ _ (P.π.f 0) (pexact 0) aexact hA
      | succ k =>
        apply reducedExact x _ _ (P.complex.d (k+1) k) (pexact (k+1)) (pexact k)
        apply Module.Flat.isSMulRegular_of_isRegular
        exact (Commute.isRegular_iff (Commute.all x)).2 hR
    · apply ShortComplex.exact_of_isZero_X₂
      apply T.map_isZero
      apply HomologicalComplex.isZero_single_obj_X
      simp
