import OMAStatements.S_mo_363696

open CategoryTheory CategoryTheory.Limits

private def admitted : ObjectProperty (ModuleCat.{0} ℚ) :=
  fun V => Module.Finite ℚ V ∧ Module.finrank ℚ V ≠ 1

private theorem sumNeOne {ι : Type} (d : ι → ℕ) (hd : ∀ i, d i ≠ 1) (s : Finset ι) :
    ∑ i ∈ s, d i ≠ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    have := hd i
    omega

private theorem productClosure : admitted.IsClosedUnderFiniteProducts := by
  classical
  constructor
  intro J _
  let := Fintype.ofFinite J
  constructor
  rintro X ⟨D⟩
  let V := fun j : J => D.diag.obj ⟨j⟩
  have good (j : J) : admitted (V j) := D.prop_diag_obj ⟨j⟩
  have inst : ∀ j, Module.Finite ℚ (V j) := fun j => (good j).1
  let hlim := (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor D.cone).symm D.isLimit
  let iso := hlim.conePointUniqueUpToIso (ModuleCat.HasLimit.productLimitCone V).isLimit
  let equiv : X ≃ₗ[ℚ] (∀ j, V j) := iso.toLinearEquiv
  refine ⟨Module.Finite.equiv equiv.symm, ?_⟩
  rw [equiv.finrank_eq, Module.finrank_pi_fintype]
  exact sumNeOne _ (fun j => (good j).2) _

theorem OMA.solution : type_of% @OMA.S_mo_363696.main := by
  classical
  let C := admitted.FullSubcategory
  have := productClosure
  have hb : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  let I : C := ⟨ModuleCat.of ℚ (ℚ × ℚ), by
    change Module.Finite ℚ (ℚ × ℚ) ∧ Module.finrank ℚ (ℚ × ℚ) ≠ 1
    exact ⟨inferInstance, by norm_num [Module.finrank_prod]⟩⟩
  let X : C := ⟨ModuleCat.of ℚ ((ℚ × ℚ) × ℚ), by
    change Module.Finite ℚ ((ℚ × ℚ) × ℚ) ∧ Module.finrank ℚ ((ℚ × ℚ) × ℚ) ≠ 1
    exact ⟨inferInstance, by norm_num [Module.finrank_prod]⟩⟩
  let r : X ⟶ I := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst ℚ (ℚ × ℚ) ℚ))
  let i : I ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl ℚ (ℚ × ℚ) ℚ))
  have hir : i ≫ r = 𝟙 I := rfl
  refine ⟨C, inferInstance, inferInstance, hb, X, r ≫ i, ?_, ⟨I,r,i,hir,rfl⟩, ?_⟩
  · simp [Category.assoc, reassoc_of% hir]
  · rintro ⟨K,s,p,hsp,hps⟩
    let f : K.obj →ₗ[ℚ] ((ℚ × ℚ) × ℚ) := s.hom.hom
    let g : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] K.obj := p.hom.hom
    have hgf (v : K.obj) : g (f v) = v :=
      congrArg (fun a : K ⟶ K => a.hom.hom v) hsp
    have hfg (z : (ℚ × ℚ) × ℚ) : f (g z) + (z.1,0) = z :=
      congrArg (fun a : X ⟶ X => a.hom.hom z) hps
    have h0 (v : K.obj) : (f v).1 = 0 := by
      have h := congrArg Prod.fst (hfg (f v))
      rw [hgf] at h
      change (f v).1 + (f v).1 = (f v).1 at h
      exact add_left_cancel (h.trans (add_zero _).symm)
    let equiv : K.obj ≃ₗ[ℚ] ℚ :=
      { (LinearMap.snd ℚ (ℚ × ℚ) ℚ).comp f with
        invFun := fun t => g (0,t)
        left_inv := by
          intro v
          change g (0, (f v).2) = v
          rw [show (0, (f v).2) = f v from Prod.ext (h0 v).symm rfl, hgf]
        right_inv := by
          intro t
          have h := congrArg Prod.snd (hfg (0,t))
          change (f (g (0,t))).2 + 0 = t at h
          simpa using h }
    exact K.property.2 (equiv.finrank_eq.trans (by simp))
