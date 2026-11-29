import OMAStatements.S_mo_447433

open CategoryTheory CategoryTheory.MonoidalCategory Module
open scoped TensorProduct

noncomputable section

private abbrev C := FGModuleCat.{0} ℚ
private def eps (n : ℕ) : ℚ := (-1)^n.factorization 2

private lemma eps_self (n) : eps n * eps n = 1 := by simp [eps,← mul_pow]
private lemma eps_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : eps (a*b) = eps a * eps b := by
  simp [eps,Nat.factorization_mul ha hb,pow_add]

private def twist (X : C) : X ≅ X where
  hom := eps (finrank ℚ X) • 𝟙 X
  inv := eps (finrank ℚ X) • 𝟙 X
  hom_inv_id := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,eps_self]
  inv_hom_id := by simp [Linear.smul_comp,Linear.comp_smul,smul_smul,eps_self]

private lemma mate (X : C) (c : ℚ) : rightAdjointMate (c • 𝟙 X) = c • 𝟙 (HasRightDual.rightDual X) := by
  rw [← rightAdjointMate_id]
  simp only [rightAdjointMate,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul]

private lemma twist_laws : OMA.S_mo_447433.IsTwist twist := by
  refine ⟨?_,?_,?_⟩
  · change eps (finrank ℚ ℚ) • 𝟙 _ = _
    simp [eps]
  · intro X Y
    have dim : finrank ℚ (X ⊗ Y : C) = finrank ℚ X * finrank ℚ Y :=
      Module.finrank_tensorProduct
    have z (hz : finrank ℚ (X ⊗ Y : C) = 0) (u v : (X ⊗ Y) ⟶ (X ⊗ Y)) : u = v := by
      haveI : Subsingleton (X ⊗ Y : C) := Module.finrank_zero_iff.mp hz
      apply FGModuleCat.hom_ext
      ext a
      exact Subsingleton.elim _ _
    by_cases hx : finrank ℚ X = 0
    · exact z (by simp [dim,hx]) _ _
    by_cases hy : finrank ℚ Y = 0
    · exact z (by simp [dim,hy]) _ _
    simp only [twist,dim,eps_mul hx hy,SymmetricCategory.symmetry,Category.comp_id,
      MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp,Linear.comp_smul,smul_smul,id_whiskerRight,whiskerLeft_id,Category.id_comp,mul_comm]
  · intro X
    have dim : finrank ℚ (HasRightDual.rightDual X : C) = finrank ℚ X := Subspace.dual_finrank_eq
    simp only [twist,dim,mate]

theorem OMA.solution : type_of% @OMA.S_mo_447433.main := by
  intro h
  let X := FGModuleCat.of ℚ ℚ
  let Y := FGModuleCat.of ℚ (ℚ × ℚ)
  let f : X ⟶ Y := FGModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
  have hdX : finrank ℚ X = 1 := Module.finrank_self ℚ
  have hdY : finrank ℚ Y = 2 := by
    change finrank ℚ (ℚ × ℚ) = 2
    simp
  have hw := h C twist twist_laws X Y f
  have h2 : eps 2 = -1 := by norm_num [eps,Nat.prime_two.factorization]
  have h1 : eps 1 = 1 := by simp [eps]
  simp only [twist,hdX,hdY,h2,h1,one_smul,neg_one_smul,Preadditive.comp_neg,
    Category.comp_id,Category.id_comp] at hw
  have hv := congrArg (fun g : X ⟶ Y => (g.hom.hom (1:ℚ)).1) hw
  change -(1:ℚ) = 1 at hv
  norm_num at hv
