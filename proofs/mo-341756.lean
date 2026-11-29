import OMAStatements.S_mo_341756

open OMA.S_mo_341756
open scoped TensorProduct

private theorem liftEmbedding {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]
    (ι σ : F →ₐ[ℚ] ℝ) : ∃ g : (integralClosure ℤ F) →+* (integralClosure ℤ F),
      ∀ x : integralClosure ℤ F, ι (g x : F) = σ (x : F) := by
  letI : Algebra F ℝ := ι.toRingHom.toAlgebra
  let a := σ.restrictNormal F
  refine ⟨NumberField.RingOfIntegers.mapRingHom a.toRingHom, ?_⟩
  intro x
  exact σ.restrictNormal_commutes F (x : F)

private theorem naturalEval {O R S : Type*} [CommRing O] [CommRing R] [CommRing S]
    (i : O →+* R) (f : R →+* S) (x : O ⊗[ℤ] R) :
    evalAlg (f.comp i) (pushAlg O f x) = f (evalAlg i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [evalAlg, pushAlg, overInt]
  | add x y hx hy => simpa only [map_add, hx, hy]

private noncomputable def character {I O R : Type*} [Fintype I] [CommRing O] [CommRing R]
    (g : I → O →+* O) (k : I → ℤ) (i : O →+* R) : Pts O R →* Rˣ where
  toFun x := ∏ s, (Units.map (evalAlg (i.comp (g s))).toRingHom.toMonoidHom x) ^ k s
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, Finset.prod_mul_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_341756.main := by
  classical
  intro F _ _ _ _ ι k _
  dsimp only
  let O := integralClosure ℤ F
  choose g hg using liftEmbedding ι
  letI := Fintype.ofFinite (F →ₐ[ℚ] ℝ)
  refine ⟨fun R _ i => character g k i, ?_, ?_⟩
  · intro R S _ _ i f x
    change (∏ s, _ ^ k s) = (Units.map f.toMonoidHom) (∏ s, _ ^ k s)
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro s _
    rw [map_zpow]
    apply congrArg (fun u : Sˣ => u ^ k s)
    apply Units.ext
    exact naturalEval (i.comp (g s)) f (x : O ⊗[ℤ] R)
  · intro R _ j x
    rw [finprod_eq_prod_of_fintype]
    change (∏ s, _ ^ k s) = ∏ s, _ ^ k s
    apply Finset.prod_congr rfl
    intro s _
    have he : (((j.comp ι.toRingHom).comp O.val.toRingHom).comp (g s)) =
        (j.comp s.toRingHom).comp O.val.toRingHom := by
      ext a
      exact congrArg j (hg s a)
    rw [he]
