import OMAStatements.S_mo_397071

open IsLocalRing

private theorem artinian_layer (A N : Type*) [CommRing A] [IsLocalRing A]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hn : maximalIdeal A ≤ Module.annihilator A N) : IsArtinian A N := by
  have ht : Module.IsTorsionBySet A N (maximalIdeal A) :=
    fun m i => Module.mem_annihilator.mp (hn i.property) m
  letI := Ideal.Quotient.field (maximalIdeal A)
  letI := ht.module
  have : IsSemisimpleModule A N := ht.isSemisimpleModule_iff.mp inferInstance
  infer_instance

private theorem artinian_killed (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (e : ℕ) (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hk : maximalIdeal A ^ e ≤ Module.annihilator A M) : IsArtinian A M := by
  induction e generalizing M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top] at hk
    exact artinian_layer A M (le_top.trans hk)
  | succ e ih =>
    let N := maximalIdeal A • (⊤ : Submodule A M)
    apply (isArtinian_iff_submodule_quotient N).mpr
    constructor
    · apply ih N
      rwa [← Submodule.annihilator_top, Submodule.le_annihilator_iff, pow_succ,
        Submodule.mul_smul, ← Submodule.le_annihilator_iff] at hk
    · apply artinian_layer A (M ⧸ N)
      rw [← SetLike.coe_subset_coe, ← Module.isTorsionBySet_iff_subset_annihilator,
        Module.isTorsionBySet_quotient_iff]
      exact fun m i hi => Submodule.smul_mem_smul hi trivial

theorem OMA.solution : type_of% @OMA.S_mo_397071.main := by
  classical
  intro S A R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnil
  obtain ⟨e,he⟩ := hnil
  letI : IsArtinian A M := artinian_killed A e M (fun r hr => Module.mem_annihilator.mpr (he r hr))
  obtain ⟨t,ht⟩ := (Algebra.FiniteType.out (R := S) (A := R))
  let ev : Derivation S R M →ₗ[A] (t → M) :=
    { toFun := fun D x => D x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective ev := by
    intro D E h
    exact Derivation.ext_of_adjoin_eq_top (t:Set R) ht
      (fun x hx => congrFun h (⟨x,hx⟩ : t))
  exact (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩).of_injective (f := ev) hi
