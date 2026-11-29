import OMAStatements.S_mo_332236
open CategoryTheory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace ConstantSections

universe u

def additive : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom f.hom.toAddMonoidHom.toMultiplicative

def integers (A : CommRingCat.{u}) : AddSubgroup A := (Int.castRingHom A).toAddMonoidHom.range

def restrictIntegers {A B : CommRingCat.{u}} (f : A ⟶ B) : integers A →+ integers B :=
  (f.hom.toAddMonoidHom.comp (integers A).subtype).codRestrict _ fun x ↦ by
    obtain ⟨n,hn⟩ := x.property
    use n
    change (n : B) = f (x : A)
    change (n : A) = x.val at hn
    rw [← hn, map_intCast]

def constantPart : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative (integers A))
  map f := GrpCat.ofHom (restrictIntegers f).toMultiplicative
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusion : constantPart.{u} ⟶ additive where
  app A := GrpCat.ofHom (integers A).subtype.toMultiplicative
  naturality _ _ _ := rfl

def sections (S : Scheme.{u}) := (Over.forget S).op ⋙ Scheme.Γ

noncomputable def line (S : Scheme.{u}) := (AffineSpace PUnit.{u+1} S).asOver S

noncomputable def lineRep (S : Scheme.{u}) :
    (sections S ⋙ additive ⋙ forget _).RepresentableBy (line S) where
  homEquiv {X} := {
    toFun := fun f ↦ Multiplicative.ofAdd (f.left.appTop (AffineSpace.coord S PUnit.unit))
    invFun := fun z ↦ Over.homMk (AffineSpace.homOfVector X.hom (fun _ : PUnit.{u+1} ↦ Multiplicative.toAdd z))
      (AffineSpace.homOfVector_over _ _)
    left_inv := by
      intro f
      apply Over.OverMorphism.ext
      apply AffineSpace.hom_ext
      · exact (AffineSpace.homOfVector_over _ _).trans f.w.symm
      · rintro ⟨⟩
        exact AffineSpace.homOfVector_appTop_coord _ _ _
    right_inv := by
      intro z
      exact AffineSpace.homOfVector_appTop_coord _ _ _ }
  homEquiv_comp f g := by
    change (f.left ≫ g.left).appTop _ = f.left.appTop (g.left.appTop _)
    rw [Scheme.Hom.comp_appTop]; rfl

lemma obstruction {S : Scheme.{u}} {R T : Over S}
    (rep : (sections S ⋙ constantPart ⋙ forget _).RepresentableBy R)
    (h01 : (0 : Γ(T.left, ⊤)) ≠ 1) : False := by
  let e := rep.homEquiv (X := R) (𝟙 R)
  obtain ⟨n, hn⟩ := (Multiplicative.toAdd e : integers Γ(R.left, ⊤)).property
  have hall (z : integers Γ(T.left, ⊤)) : z.val = (n : Γ(T.left, ⊤)) := by
    obtain ⟨f,hf⟩ := (rep.homEquiv (X := T)).surjective (Multiplicative.ofAdd z)
    have h := rep.homEquiv_comp f (𝟙 R)
    rw [Category.comp_id, hf] at h
    change (Multiplicative.ofAdd z) = Multiplicative.ofAdd (restrictIntegers f.left.appTop (Multiplicative.toAdd e)) at h
    change (n : Γ(R.left, ⊤)) = (Multiplicative.toAdd e : integers Γ(R.left, ⊤)).val at hn
    change z = restrictIntegers f.left.appTop (Multiplicative.toAdd e) at h
    rw [h]
    change f.left.appTop (Multiplicative.toAdd e : integers Γ(R.left, ⊤)).val = _
    rw [← hn, map_intCast]
  have hz := hall ⟨0, ⟨0, by simp⟩⟩
  have ho := hall ⟨1, ⟨1, by simp⟩⟩
  exact h01 (hz.trans ho.symm)

lemma example_false : type_of% @OMA.S_mo_332236.main.{u} := by
  intro hall
  let A := CommRingCat.of (ULift.{u} ℤ)
  let S := Spec A
  obtain ⟨R,⟨iso⟩⟩ := hall S (line S) (sections S ⋙ additive) (sections S ⋙ constantPart)
    ⟨(lineRep S).toIso⟩ (Functor.whiskerLeft (sections S) inclusion) (fun T ↦
      ConcreteCategory.mono_of_injective _ (fun _ _ h ↦ Subtype.ext h))
  let T : Over S := Over.mk (𝟙 S)
  apply obstruction (T := T) (Functor.representableByEquiv.symm iso)
  intro hz
  have h := congrArg (fun z ↦ (Scheme.ΓSpecIso A).hom z) hz
  change (Scheme.ΓSpecIso A).hom 0 = (Scheme.ΓSpecIso A).hom 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

end ConstantSections

theorem OMA.solution : type_of% @OMA.S_mo_332236.main := ConstantSections.example_false
