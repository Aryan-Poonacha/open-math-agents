import OMAStatements.S_mo_332874

open CategoryTheory CategoryTheory.Limits

universe u

theorem mPres {A B : ModuleCat.{u} ℂ} (f g : A ⟶ B) [IsReflexivePair f g] :
    PreservesColimit (parallelPair f g) (forget (ModuleCat.{u} ℂ)) := by
  have hsf : ∀ b : B, f (commonSection f g b) = b := fun b =>
    ConcreteCategory.congr_hom (section_comp_left f g) b
  have hsg : ∀ b : B, g (commonSection f g b) = b := fun b =>
    ConcreteCategory.congr_hom (section_comp_right f g) b
  have hw : f ≫ coequalizer.π f g = g ≫ coequalizer.π f g := coequalizer.condition f g
  have hsurj : Function.Surjective (coequalizer.π f g) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hker : ∀ x y : B, coequalizer.π f g x = coequalizer.π f g y →
      ∃ a : A, f a = x ∧ g a = y := by
    intro x y hxy
    let Wr : Submodule ℂ B := LinearMap.range (f.hom - g.hom)
    let q : B ⟶ ModuleCat.of ℂ (B ⧸ Wr) := ModuleCat.ofHom Wr.mkQ
    have hq : f ≫ q = g ≫ q := by
      ext a
      show Wr.mkQ (f a) = Wr.mkQ (g a)
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨a, rfl⟩
    have hd : ∀ b : B, coequalizer.desc q hq (coequalizer.π f g b) = q b := fun b =>
      ConcreteCategory.congr_hom (coequalizer.π_desc q hq) b
    have h1 : q x = q y := by rw [← hd x, ← hd y, hxy]
    have h2 : x - y ∈ Wr := by
      have : Wr.mkQ x = Wr.mkQ y := h1
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ := h2
    have ha0' : f a0 - g a0 = x - y := ha0
    refine ⟨a0 + commonSection f g (y - g a0), ?_, ?_⟩
    · rw [map_add, hsf]
      have e : f a0 + (y - g a0) = f a0 - g a0 + y := by abel
      rw [e, ha0']; abel
    · rw [map_add, hsg]; abel
  refine preservesColimit_of_preserves_colimit_cocone (coequalizerIsCoequalizer f g) ?_
  refine (isColimitMapCoconeCoforkEquiv (forget (ModuleCat.{u} ℂ)) hw).symm ?_
  refine Cofork.IsColimit.mk' _ fun t => ?_
  have hcond : ∀ a : A, t.π (f a) = t.π (g a) := fun a =>
    ConcreteCategory.congr_hom t.condition a
  have hwd : ∀ x y : B, coequalizer.π f g x = coequalizer.π f g y → t.π x = t.π y := by
    intro x y hxy
    obtain ⟨a, rfl, rfl⟩ := hker x y hxy
    exact hcond a
  refine ⟨TypeCat.ofHom (fun z => t.π (Function.surjInv hsurj z)), ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact hwd _ _ (Function.surjInv_eq hsurj _)
  · intro m hm
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    have h1 : m (coequalizer.π f g x) = t.π x := ConcreteCategory.congr_hom hm x
    rw [h1]
    exact (hwd _ _ (Function.surjInv_eq hsurj _)).symm

theorem OMA.solution : type_of% @OMA.S_mo_332874.main := by
  have : Monad.PreservesColimitOfIsReflexivePair (forget (ModuleCat.{0} ℂ)) :=
    ⟨fun _ _ f g _ => mPres f g⟩
  exact ⟨Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms (ModuleCat.adj ℂ)⟩
