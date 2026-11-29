import OMAStatements.S_mo_153474

namespace OMA.S_mo_153474
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace Topology Set
private abbrev R := CommRingCat.of (ZMod 2)
private noncomputable abbrev C (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) CommRingCat.{0}).obj R

private noncomputable def si (X : TopCat.{0}) (x : X) : TopCat.Presheaf.stalk (C X).obj x ≅ R := by
  let F := (Functor.const (Opens X)ᵒᵖ).obj R
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X) F
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat F
  refine (asIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map η)).symm ≪≫ ?_
  change colimit ((Functor.const (OpenNhds x)ᵒᵖ).obj R) ≅ R
  exact (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ _)

private noncomputable def space (X : TopCat.{0}) : LocallyRingedSpace where
  carrier := X
  presheaf := (C X).obj
  IsSheaf := (C X).property
  isLocalRing x := (si X x).commRingCatIsoToRingEquiv.symm.isLocalRing

private noncomputable def shEquiv (X : TopCat.{0}) (A : LocallyRingedSpace.{0}) (f : A.toTopCat ⟶ X) :
    ((C X).obj ⟶ (TopCat.Presheaf.pushforward CommRingCat f).obj A.presheaf) ≃
    (R ⟶ A.presheaf.obj (op ⊤)) := by
  let B := (TopCat.Sheaf.pushforward CommRingCat f).obj A.sheaf
  let e := (constantSheafAdj (Opens.grothendieckTopology X) CommRingCat (isTerminalTop (α:=Opens X))).homEquiv R B
  let et : ((C X).obj ⟶ B.obj) ≃ (C X ⟶ B) := ⟨ObjectProperty.homMk,fun k => k.hom,fun _ => rfl,fun _ => rfl⟩
  exact et.trans e

private theorem subR (B : CommRingCat.{0}) (f g : R ⟶ B) : f=g :=
  CommRingCat.hom_ext (Subsingleton.elim f.hom g.hom)

private noncomputable def build {X : TopCat.{0}} {A : LocallyRingedSpace.{0}} (f : A.toTopCat ⟶ X)
    (r : R ⟶ A.presheaf.obj (op ⊤)) : A ⟶ space X where
  base := f
  c := (shEquiv X A f).symm r
  prop x := by
    constructor; intro z h
    let e := (si X (f x)).commRingCatIsoToRingEquiv
    have hn : e z ≠ 0 := by
      intro hz
      have eq : z=0 := e.injective (hz.trans (map_zero e).symm)
      rw [eq,map_zero] at h
      exact not_isUnit_zero h
    have hu : IsUnit (e z : ZMod 2) := isUnit_iff_ne_zero.2 hn
    exact (e.symm_apply_apply z) ▸ hu.map e.symm.toMonoidHom

private theorem homEq {A : LocallyRingedSpace.{0}} {X : TopCat.{0}} (f g : A ⟶ space X)
    (he : f.base = g.base) : f=g := by
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.Hom.ext _ _ he
  apply (shEquiv X A g.base).injective
  apply subR

private noncomputable def sections {X : TopCat.{0}} {A : LocallyRingedSpace.{0}} (f : A ⟶ space X) :
    R ⟶ A.presheaf.obj (op ⊤) := shEquiv X A f.base f.c

private abbrev S := ℝ
private def coTop : TopologicalSpace S where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter s t hs ht := by
    rintro ⟨x,hx,htx⟩; rw [compl_inter]; exact (hs ⟨x,hx⟩).union (ht ⟨x,htx⟩)
  isOpen_sUnion U h := by
    rintro ⟨x,V,hV,hx⟩
    exact (h V hV ⟨x,hx⟩).mono (compl_subset_compl.mpr (subset_sUnion_of_mem hV))
private def coarse : TopCat.{0} := @TopCat.of S coTop
private def disc : TopCat.{0} := @TopCat.of S ⊥

private instance : DiscreteTopology disc := ⟨rfl⟩

private theorem closedCount {s : Set coarse} (h : s.Countable) : IsClosed s := by
  rw [← isOpen_compl_iff]; change (sᶜ.Nonempty → sᶜᶜ.Countable); simpa using fun _ => h

private theorem finiteCompact {K : Set coarse} (hk : IsCompact K) : K.Finite := by
  classical
  by_contra hn
  obtain ⟨B,hB,hc,hI⟩ := Set.Infinite.exists_subset_countable_infinite hn
  have cb := hk.of_isClosed_subset (closedCount hc) hB
  haveI : DiscreteTopology B := discreteTopology_iff_forall_isOpen.2 fun U => by
    let V : Set coarse := (Subtype.val '' Uᶜ)ᶜ
    have hV : IsOpen V := (closedCount (hc.mono (show Subtype.val '' Uᶜ ⊆ B from by rintro y ⟨x,hx,rfl⟩; exact x.2))).isOpen_compl
    have eq : Subtype.val ⁻¹' V = U := by ext x; simp [V]
    exact eq ▸ (hV.preimage continuous_subtype_val)
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  exact hI (finite_coe_iff.mp finite_of_compact_of_discrete)

private theorem discreteLift {A : TopCat.{0}} [CompactSpace A] (f : A ⟶ coarse) :
    Continuous (show A → disc from f) := by
  have fin := finiteCompact (isCompact_range f.hom.continuous)
  have fibers (x : disc) : IsOpen (f ⁻¹' {x}) := by
    let V : Set coarse := (range f \ {x})ᶜ
    have hV : IsOpen V := (closedCount (fin.sdiff.countable)).isOpen_compl
    have eq : f ⁻¹' V = f ⁻¹' {x} := by ext y; simp [V,mem_range_self]
    exact eq ▸ hV.preimage f.hom.continuous
  exact continuous_discrete_rng.mpr fibers

private theorem noScheme (Z : Scheme.{0}) (iso : space coarse ≅ Z.toLocallyRingedSpace) : False := by
  let H : coarse ≃ₜ Z := TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso iso)
  let x : coarse := (0:ℝ)
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (X:=Z) (x:=H x) (U:=⊤) trivial
  let V : Set coarse := H ⁻¹' (U : Set Z)
  have hv : IsOpen V := U.isOpen.preimage H.continuous
  have hc : IsCompact V := H.isClosedEmbedding.isCompact_preimage hu.isCompact
  have hcnt := (finiteCompact hc).countable
  have hcom : Vᶜ.Countable := hv ⟨x,hx⟩
  have un : (univ : Set coarse).Countable := by simpa using hcnt.union hcom
  exact (not_countable_univ (α:=ℝ)) un

private noncomputable def discreteScheme : Scheme.{0} := by
  apply LocallyRingedSpace.IsOpenImmersion.scheme (space disc)
  intro x
  let P := Spec R
  haveI : Subsingleton P.toTopCat := inferInstanceAs (Subsingleton (PrimeSpectrum (ZMod 2)))
  let base : P.toLocallyRingedSpace.toTopCat ⟶ disc := TopCat.const x
  let f : P.toLocallyRingedSpace ⟶ space disc := build base (Scheme.ΓSpecIso R).inv
  haveI (z : P.toLocallyRingedSpace) : IsIso (f.stalkMap z) := by
    have iz : (P.presheaf.stalk z) ≅ R := by
      have ez : z = IsLocalRing.closedPoint R := Subsingleton.elim _ _
      rw [ez]; exact stalkClosedPointIso R
    let j := (si disc x) ≪≫ iz.symm
    have eq : f.stalkMap z = j.hom := by
      apply (cancel_epi (si disc x).inv).1
      exact subR _ _ _
    exact eq ▸ j.isIso_hom
  refine ⟨R,f,⟨IsLocalRing.closedPoint R,rfl⟩,LocallyRingedSpace.IsOpenImmersion.of_stalk_iso f ?_⟩
  change IsOpenEmbedding base
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap base.hom.continuous
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => isOpen_discrete _)

private noncomputable def morphEquiv (A : Scheme.{0}) (ha : IsAffine A) :
    (A.toLocallyRingedSpace ⟶ space coarse) ≃ (A.toLocallyRingedSpace ⟶ space disc) where
  toFun f := build (X:=disc) (A:=A.toLocallyRingedSpace) (@TopCat.ofHom _ _ A.toTopCat.str disc.str ⟨fun t => f.base t,discreteLift f.base⟩) (sections f)
  invFun g := build (X:=coarse) (A:=A.toLocallyRingedSpace) (@TopCat.ofHom _ _ A.toTopCat.str coarse.str ⟨fun t => g.base t,(show @Continuous disc coarse disc.str coarse.str id from continuous_of_discreteTopology).comp g.base.hom.continuous⟩) (sections g)
  left_inv f := homEq _ _ rfl
  right_inv g := homEq _ _ rfl

end OMA.S_mo_153474

open CategoryTheory AlgebraicGeometry OMA.S_mo_153474 in
theorem OMA.solution : type_of% @OMA.S_mo_153474.main := by
  refine ⟨space coarse,discreteScheme,fun Z ⟨e⟩ => noScheme Z e,morphEquiv,?_⟩
  intro A B hA hB u v
  exact homEq _ _ rfl
