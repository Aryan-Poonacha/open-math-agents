import OMAStatements.S_mo_27360

namespace ResolutionCohomology
open OMA.S_mo_27360 CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u
variable {A : Type u} [CommRing A] (M N : ModuleCat.{u} A) (I : InjectiveResolution N)

noncomputable def classMap (n : ℕ) : cycles M I n →ₗ[A] Ext.{u} M N n where
  toFun f := I.extMk f.val (n+1) rfl f.property
  map_add' f g := (I.add_extMk f.val g.val (n+1) rfl f.property g.property).symm
  map_smul' c f := by
    have h := I.mk₀_comp_extMk f.val (n+1) rfl f.property (c • 𝟙 M)
    simpa [Ext.mk₀_smul] using h.symm

theorem onto (n : ℕ) : Function.Surjective (classMap M N I n) := by
  intro e
  obtain ⟨f,hf,he⟩ := I.extMk_surjective e (n+1) rfl
  exact ⟨⟨f,hf⟩,he⟩

theorem exact_pos (n : ℕ) : LinearMap.ker (classMap M N I (n+1)) = boundaries M I (n+1) := by
  ext f
  exact I.extMk_eq_zero_iff f.val (n+2) rfl f.property n rfl

theorem finite0 [IsNoetherianRing A] [Module.Finite A M] [Module.Finite A N] :
    Module.Finite A (cycles M I 0) := by
  have : Module.Finite A (M ⟶ N) := Module.Finite.equiv ModuleCat.homLinearEquiv.symm
  let p : (M ⟶ N) →ₗ[A] cycles M I 0 := (Linear.rightComp A M (I.ι.f 0)).codRestrict _
    (fun f => by change (f ≫ I.ι.f 0) ≫ I.cocomplex.d 0 1 = 0; rw [Category.assoc,I.ι_f_zero_comp_complex_d,comp_zero])
  apply Module.Finite.of_surjective p
  intro f
  obtain ⟨g,hg⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork f.val f.property
  exact ⟨g,Subtype.ext hg⟩

end ResolutionCohomology

open CategoryTheory OMA.S_mo_27360 ResolutionCohomology in
theorem OMA.solution : type_of% @OMA.S_mo_27360.main := by
  intro A _ _ M N _ _ I n
  cases n with
  | zero =>
    have := finite0 M N I
    infer_instance
  | succ n =>
    rw [← exact_pos M N I n]
    exact Module.Finite.equiv ((classMap M N I (n+1)).quotKerEquivOfSurjective (onto M N I _)).symm
