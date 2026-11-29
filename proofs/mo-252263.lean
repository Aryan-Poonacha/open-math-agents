import OMAStatements.S_mo_252263

open Module
open scoped TensorProduct

noncomputable section

private lemma regular_module {k A V : Type*} [Field k] [Ring A] [Algebra k A] [IsSimpleRing A]
    [FiniteDimensional k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] (hd : finrank k V = finrank k A) : Nonempty (A ≃ₗ[A] V) := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  have : Module.Finite A V := .of_restrictScalars_finite k A V
  obtain ⟨a,_,I,hI,⟨eA⟩⟩ := (IsSimpleRing.isIsotypic A A).linearEquiv_fun
  have htype : IsIsotypicOfType A V I := by
    intro J hJ
    obtain ⟨I',⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A J
    have : IsSimpleModule A I' := IsSimpleModule.congr e.symm
    exact ⟨e.trans ((IsSimpleRing.isIsotypic A A I I').some)⟩
  obtain ⟨b,⟨eV⟩⟩ := htype.linearEquiv_fun
  have : FiniteDimensional k I := FiniteDimensional.of_injective (I.subtype.restrictScalars k) I.subtype_injective
  have dA := (eA.restrictScalars k).finrank_eq
  have dV := (eV.restrictScalars k).finrank_eq
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at dA dV
  have : Nontrivial I := IsSimpleModule.nontrivial A I
  have hp : 0 < finrank k I := Module.finrank_pos
  have hab : a = b := Nat.eq_of_mul_eq_mul_right hp (dA.symm.trans (hd.symm.trans dV))
  subst b
  exact ⟨eA.trans eV.symm⟩

private def scalarEmbedding {k A K V : Type*} [Field k] [Ring A] [Field K] [Algebra k A]
    [Algebra k K] [AddCommGroup V] [Module A V] [Module K V] [Module k V]
    [IsScalarTower k A V] [IsScalarTower k K V] [SMulCommClass A K V]
    (e : A ≃ₗ[A] V) : K →ₐ[k] A := by
  let f := fun t : K => e.symm (t • e 1)
  have hf (t : K) : e (f t) = t • e 1 := e.apply_symm_apply _
  have act (a : A) (t : K) : e (a * f t) = t • e a := by
    calc
      _ = a • e (f t) := e.map_smul a _
      _ = t • (a • e 1) := by rw [hf,smul_comm]
      _ = _ := by rw [← e.map_smul]; simp
  exact
    { toFun := f
      map_zero' := e.injective (by rw [hf,zero_smul,map_zero])
      map_one' := e.injective (by rw [hf,one_smul])
      map_add' := fun t s => e.injective (by rw [map_add,hf,hf,hf,add_smul])
      map_mul' := fun t s => e.injective (by rw [act,hf,hf,← mul_smul,mul_comm])
      commutes' := fun r => e.injective (by
        rw [hf,algebraMap_smul]
        have hh := (e.restrictScalars k).map_smul r (1:A)
        simpa [Algebra.smul_def] using hh.symm) }

theorem OMA.solution : type_of% @OMA.S_mo_252263.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ _ n hA hK hs
  obtain ⟨s⟩ := hs
  refine ⟨K,inferInstance,inferInstance,inferInstance,hK,inferInstance,inferInstance,?_,⟨s⟩⟩
  let V := Fin n → K
  let ρ : A →ₐ[k] Module.End K V :=
    (((Matrix.toLinAlgEquiv'.toAlgHom.comp s.toAlgHom).restrictScalars k)).comp Algebra.TensorProduct.includeRight
  letI : Module A V := Module.compHom V ρ.toRingHom
  haveI : IsScalarTower k A V := IsScalarTower.of_algebraMap_smul fun t v => by
    change ρ (algebraMap k A t) v = t • v
    rw [ρ.commutes]
    rfl
  haveI : SMulCommClass A K V := ⟨fun a t v => (ρ a).map_smul t v⟩
  have hd : finrank k V = finrank k A := by
    change finrank k (Fin n → K) = _
    simp [Module.finrank_pi_fintype,hK,hA,pow_two]
  obtain ⟨e⟩ := regular_module hd
  exact ⟨scalarEmbedding e⟩
