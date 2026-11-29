import OMAStatements.S_mo_324939

namespace MO324

open Set Function
private abbrev G := FreeGroup (Fin 2)
private abbrev A (k : Type*) [Field k] := MonoidAlgebra k G
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private def compatible (ρ : Representation k G V) (E : Submodule k V)
    (σ : Representation k G E) : Prop :=
  ∀ (i : Fin 2) (x : E), ρ (FreeGroup.of i) x ∈ E →
    ((σ (FreeGroup.of i) x : E) : V) = ρ (FreeGroup.of i) x

private lemma extension (T : V →ₗ[k] V) (hT : Injective T)
    (E : Submodule k V) [FiniteDimensional k E] :
    ∃ u : E ≃ₗ[k] E, ∀ x : E, T x ∈ E → (u x : V) = T x := by
  let D : Submodule k E := E.comap (T.comp E.subtype)
  let f : D →ₗ[k] E := ((T.comp E.subtype).comp D.subtype).codRestrict E fun x ↦ x.2
  have hf : Injective f := fun x y h ↦ Subtype.ext (Subtype.ext (hT (congrArg Subtype.val h)))
  let e := LinearEquiv.ofInjective f hf
  obtain ⟨u,hu⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨u,fun x hx ↦ ?_⟩
  have h := congrArg Subtype.val (hu ⟨x,hx⟩)
  exact h.symm

private lemma exists_compatible (ρ : Representation k G V) (E : Submodule k V)
    [FiniteDimensional k E] : ∃ σ : Representation k G E, compatible ρ E σ := by
  choose u hu using fun i : Fin 2 ↦ extension (ρ (FreeGroup.of i))
    (ρ.apply_bijective _).injective E
  let σ : Representation k G E := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp
    (FreeGroup.lift u)
  exact ⟨σ, fun i x hx ↦ by simpa [σ,FreeGroup.lift_apply_of] using hu i x hx⟩

private lemma word_steps (ρ : Representation k G V) (g : G) (v : V) :
    ∃ S : Finset V, ∀ (E : Submodule k V) (σ : Representation k G E),
      compatible ρ E σ → (↑S : Set V) ⊆ E → ∀ hv : v ∈ E,
        ((σ g ⟨v,hv⟩ : E) : V) = ρ g v := by
  classical
  induction g using FreeGroup.induction_on generalizing v with
  | C1 => exact ⟨∅,fun E σ _ _ hv ↦ by simp⟩
  | of i =>
    refine ⟨{ρ (FreeGroup.of i) v}, fun E σ hc hS hv ↦ hc i ⟨v,hv⟩ (hS ?_)⟩
    simp
  | inv_of i _ =>
    let g : G := FreeGroup.of i
    let w := ρ g⁻¹ v
    refine ⟨{w}, fun E σ hc hS hv ↦ ?_⟩
    have hw : w ∈ E := hS (by simp)
    have hgw : ρ g w = v := ρ.self_inv_apply g v
    have he : σ g ⟨w,hw⟩ = ⟨v,hv⟩ :=
      Subtype.ext ((hc i ⟨w,hw⟩ (hgw ▸ hv)).trans hgw)
    change ((σ g⁻¹ ⟨v,hv⟩ : E) : V) = w
    rw [← he, σ.inv_self_apply]
  | mul g h h₁ h₂ =>
    obtain ⟨S,hS⟩ := h₁ (ρ h v)
    obtain ⟨T,hT⟩ := h₂ v
    refine ⟨S ∪ T,fun E σ hc hST hv ↦ ?_⟩
    have ht := hT E σ hc (fun z hz ↦ hST (Finset.mem_union_right _ hz)) hv
    have hm : ρ h v ∈ E := ht ▸ (σ h ⟨v,hv⟩).2
    have he : σ h ⟨v,hv⟩ = ⟨ρ h v,hm⟩ := Subtype.ext ht
    simpa only [map_mul, Module.End.mul_apply, he] using
      hS E σ hc (fun z hz ↦ hST (Finset.mem_union_left _ hz)) hm

private lemma algebra_steps (ρ : Representation k G V) (r : A k) (v : V) :
    ∃ S : Finset V, ∀ (E : Submodule k V) (σ : Representation k G E),
      compatible ρ E σ → (↑S : Set V) ⊆ E → ∀ hv : v ∈ E,
        ((σ.asAlgebraHom r ⟨v,hv⟩ : E) : V) = ρ.asAlgebraHom r v := by
  classical
  induction r using MonoidAlgebra.induction_on with
  | of g => simpa only [Representation.asAlgebraHom_of] using word_steps ρ g v
  | add r s hr hs =>
    obtain ⟨S,hS⟩ := hr
    obtain ⟨T,hT⟩ := hs
    refine ⟨S ∪ T, fun E σ hc hST hv ↦ ?_⟩
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    rw [hS E σ hc (fun z hz ↦ hST (Finset.mem_union_left _ hz)) hv,
      hT E σ hc (fun z hz ↦ hST (Finset.mem_union_right _ hz)) hv]
  | smul c r hr =>
    obtain ⟨S,hS⟩ := hr
    refine ⟨S,fun E σ hc hST hv ↦ ?_⟩
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hS E σ hc hST hv]

private lemma infinite_group : Infinite G := by
  let f : G →* Multiplicative ℤ := FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  apply Infinite.of_injective (fun n : ℕ ↦ (FreeGroup.of (0 : Fin 2)) ^ n)
  intro n m h
  have eq := congrArg (fun g ↦ Multiplicative.toAdd (f g)) h
  simpa [f,FreeGroup.lift_apply_of] using eq

private lemma not_finite_faithful {M : Type*} [AddCommGroup M] [Module (A k) M]
    [FaithfulSMul (A k) M] {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (σ : Representation k G E) (l : M →ₗ[A k] σ.asModule) (hl : Injective l) : False := by
  have hinj : Injective σ.asAlgebraHom := by
    intro a b hab
    apply eq_of_smul_eq_smul (α := M)
    intro m
    apply hl
    rw [map_smul, map_smul]
    apply σ.asModuleEquiv.injective
    simp only [Representation.asModuleEquiv_map_smul,hab]
  have _ : FiniteDimensional k (A k) := FiniteDimensional.of_injective σ.asAlgebraHom.toLinearMap hinj
  have _ : Infinite G := infinite_group
  have _ : Finite G := (MonoidAlgebra.basis G k).linearIndependent.finite
  exact _root_.not_finite G

private lemma impossible (k : Type*) [Field k] (M : Type*) [AddCommGroup M] [Module k M] [Module (A k) M]
    [IsScalarTower k (A k) M]
    [FaithfulSMul (A k) M] [IsSimpleModule (A k) M] [Module.FinitePresentation (A k) M] : False := by
  classical
  have _ : Nontrivial M := IsSimpleModule.nontrivial (A k) M
  obtain ⟨m,hm⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton (A k) M m
  have hf : Surjective f := IsSimpleModule.toSpanSingleton_surjective (A k) hm
  obtain ⟨rels,hs⟩ := Module.FinitePresentation.fg_ker f hf
  let ρ : Representation k G M := Representation.ofModule' M
  choose S hS using fun r : (A k) ↦ algebra_steps ρ r m
  let allv := insert m (rels.biUnion S)
  let E := Submodule.span k (↑allv : Set M)
  have _ : FiniteDimensional k E := Module.Finite.span_finset k allv
  obtain ⟨σ,hσ⟩ := exists_compatible ρ E
  have hv : m ∈ E := Submodule.subset_span (Finset.mem_insert_self ..)
  let m' : σ.asModule := σ.asModuleEquiv.symm ⟨m,hv⟩
  let q := LinearMap.toSpanSingleton (A k) σ.asModule m'
  have hker : f.ker ≤ q.ker := by
    rw [← hs, Submodule.span_le]
    intro r hr
    have hin : (↑(S r) : Set M) ⊆ E := fun z hz ↦ Submodule.subset_span
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r,hr,hz⟩))
    have hfr : f r = 0 := by
      apply (show r ∈ f.ker from hs ▸ Submodule.subset_span hr)
    have hcompare := hS r E σ hσ hin hv
    have hzero : ρ.asAlgebraHom r m = 0 := by
      have eh : ρ.asAlgebraHom = Algebra.lsmul k k M :=
        (MonoidAlgebra.lift k _ G).apply_symm_apply _
      rw [eh]
      exact hfr
    change r • m' = 0
    apply σ.asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, map_zero]
    exact Subtype.ext (hcompare.trans hzero)
  let l := (f.ker.liftQ q hker).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hl (r : (A k)) : l (f r) = q r := by
    simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hn : l ≠ 0 := by
    intro heq
    have h := hl 1
    rw [heq,LinearMap.zero_apply] at h
    have hv' : m' = 0 := by simpa [q] using h.symm
    apply hm
    have hv0 := congrArg (fun z : σ.asModule ↦ ((σ.asModuleEquiv z : E) : M)) hv'
    simpa [m'] using hv0
  exact not_finite_faithful σ l (LinearMap.injective_of_ne_zero hn)

end MO324

open MO324 in
theorem OMA.solution : type_of% @OMA.S_mo_324939.main := by
  intro k inst
  dsimp only
  rintro ⟨M,hf,hs,hp⟩
  let _ : Module k M := Module.compHom M (algebraMap k (A k))
  let _ : IsScalarTower k (A k) M := ⟨fun c r x ↦ by
    change (c • r) • x = (algebraMap k (A k) c) • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩
  exact impossible k M
