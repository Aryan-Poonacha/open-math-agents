import OMAStatements.S_mo_265867
/-!
Source: https://mathoverflow.net/questions/265867
Credit: @Aryan-Poonacha
I read the question and all five comments. Todd Trimble (2017-03-29)
notes the criterion involving full faithfulness of the forgetful functor.
The counterexample uses pairs of elements of an abelian group with equal doubles.
-/
open CategoryTheory CategoryTheory.Limits Function
namespace OMA.Double
noncomputable section
universe u
private abbrev Ab := AddCommGrpCat.{u}

private def pairs (A : Ab.{u}) : AddSubgroup (A × A) where
  carrier := {p | p.1+p.1 = p.2+p.2}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h h'
    change a+a=b+b at h
    change c+c=d+d at h'
    change (a+c)+(a+c)=(b+d)+(b+d)
    rw [add_add_add_comm a c a c,h,h',add_add_add_comm]
  neg_mem' := by
    rintro ⟨a,b⟩ h
    change a+a=b+b at h
    change -a + -a = -b + -b
    simpa only [neg_add] using congrArg Neg.neg h

private abbrev Obj (A : Ab.{u}) := AddCommGrpCat.of (pairs A)

private def pairMap {A B : Ab.{u}} (f : A ⟶ B) : Obj A ⟶ Obj B :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(f x.1.1,f x.1.2),by
                          change f x.1.1 + f x.1.1 = f x.1.2 + f x.1.2
                          simpa only [map_add] using congrArg f.hom x.2⟩
      map_zero' := Subtype.ext (Prod.ext f.hom.map_zero f.hom.map_zero)
      map_add' := fun x y => Subtype.ext (Prod.ext (f.hom.map_add ..) (f.hom.map_add ..)) }

private def P : Ab.{u} ⥤ Ab.{u} where
  obj := Obj
  map := pairMap
  map_id _ := rfl
  map_comp _ _ := rfl

private def diag (A : Ab.{u}) : A ⟶ Obj A :=
  AddCommGrpCat.ofHom { toFun := fun x => ⟨(x,x),rfl⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

private def flatten (A : Ab.{u}) : Obj (Obj A) ⟶ Obj A :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(x.1.1.1.1,x.1.2.1.2),by
                          have he := congrArg (fun t : Obj A => t.1.1) x.2
                          exact he.trans x.1.2.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private def mon : CategoryTheory.Monad Ab.{u} where
  toFunctor := P
  η := { app := diag, naturality := fun _ _ _ => rfl }
  μ := { app := flatten, naturality := fun _ _ _ => rfl }
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

private def p₁ (A : Ab.{u}) : Obj A ⟶ A :=
  AddCommGrpCat.ofHom ((AddMonoidHom.fst _ _).comp (pairs A).subtype)
private def p₂ (A : Ab.{u}) : Obj A ⟶ A :=
  AddCommGrpCat.ofHom ((AddMonoidHom.snd _ _).comp (pairs A).subtype)
private def twice (A : Ab.{u}) : A ⟶ A := 𝟙 A + 𝟙 A

private def mkLift {A B : Ab.{u}} (f g : B ⟶ A) (h : f ≫ twice A = g ≫ twice A) :
    B ⟶ Obj A :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(f x,g x),ConcreteCategory.congr_hom h x⟩
      map_zero' := Subtype.ext (Prod.ext f.hom.map_zero g.hom.map_zero)
      map_add' := fun _ _ => Subtype.ext (Prod.ext (f.hom.map_add ..) (g.hom.map_add ..)) }

private lemma pb (A : Ab.{u}) : IsPullback (p₁ A) (p₂ A) (twice A) (twice A) := by
  have sq : CommSq (p₁ A) (p₂ A) (twice A) (twice A) := ⟨ConcreteCategory.hom_ext _ _ (fun x => x.2)⟩
  apply IsPullback.of_isLimit' sq
  refine PullbackCone.IsLimit.mk _ (fun s => mkLift s.fst s.snd s.condition) (fun _ => rfl)
    (fun _ => rfl) ?_
  intro s m hm hn
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom hm x) (ConcreteCategory.congr_hom hn x))

-- Filtered colimits and coproducts in Ab are exact. Their colimit functor
-- therefore carries the pointwise pullback of doubling to the same pullback.
private lemma preserveShape (J : Type u) [Category.{u} J] [HasExactColimitsOfShape J Ab.{u}] :
    PreservesColimitsOfShape J P.{u} where
  preservesColimit {F} := by
    let a : F ⋙ P ⟶ F := {app := fun j => p₁ (F.obj j), naturality := fun _ _ _ => rfl}
    let b : F ⋙ P ⟶ F := {app := fun j => p₂ (F.obj j), naturality := fun _ _ _ => rfl}
    let d : F ⟶ F := 𝟙 F + 𝟙 F
    have hp : IsPullback a b d d := IsPullback.of_forall_isPullback_app (fun j => pb (F.obj j))
    have hp' := hp.map (colim : (J ⥤ Ab.{u}) ⥤ Ab.{u})
    have hd : colim.map d = twice (colimit F) := by
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_map]
      change (𝟙 _ + 𝟙 _) ≫ _ = _ ≫ (𝟙 _ + 𝟙 _)
      simp [Preadditive.add_comp,Preadditive.comp_add]
    rw [hd] at hp'
    have hq := pb (colimit F)
    let e := hp'.isoIsPullback _ _ hq
    have h : colimit.post F P = e.hom := by
      apply hq.hom_ext
      · rw [show e.hom ≫ p₁ _ = colim.map a from hp'.isoIsPullback_hom_fst _ _ hq]
        apply colimit.hom_ext
        intro j
        erw [colimit.ι_post_assoc F P j, colimit.ι_map]
        rfl
      · rw [show e.hom ≫ p₂ _ = colim.map b from hp'.isoIsPullback_hom_snd _ _ hq]
        apply colimit.hom_ext
        intro j
        erw [colimit.ι_post_assoc F P j, colimit.ι_map]
        rfl
    have : IsIso (colimit.post F P) := by
      rw [h]
      exact e.isIso_hom
    exact preservesColimit_of_isIso_post _ _

private abbrev Z := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev F₂ := AddCommGrpCat.of (ULift.{u} (ZMod 2))

private lemma projZ : Projective Z.{u} :=
  (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
    (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)

private lemma compactZ (J : Type u) [Category.{u} J] [IsFiltered J] :
    PreservesColimitsOfShape J (coyoneda.obj (Opposite.op Z.{u})) :=
  preservesColimitsOfShape_of_natIso AddCommGrpCat.coyonedaObjIsoForget.symm

private def fromZ (A : Ab.{u}) (x : A) : Z.{u} ⟶ A :=
  AddCommGrpCat.ofHom (uliftZMultiplesHom A x)

private def cover (A : Ab.{u}) : (∐ fun _ : A => Z.{u}) ⟶ A :=
  Sigma.desc (fun x : A => fromZ A x)

private instance coverEpi (A : Ab.{u}) : Epi (cover A) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  refine ⟨Sigma.ι (fun _ : A => Z.{u}) x (1 : ULift ℤ),?_⟩
  have h := ConcreteCategory.congr_hom (Sigma.ι_desc (fun x : A => fromZ A x) x) (1 : ULift ℤ)
  apply h.trans
  change (1 : ℤ) • x = x
  exact one_zsmul x

private lemma presentation (X : Ab.{u}) :
    ∃ (I₁ I₀ : Type u) (d : (∐ fun _ : I₁ => Z.{u}) ⟶ (∐ fun _ : I₀ => Z.{u}))
      (q : (∐ fun _ : I₀ => Z.{u}) ⟶ X) (h : d ≫ q = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ q h)) := by
  let q := cover X
  let e := cover (kernel q)
  have : Epi e := coverEpi (kernel q)
  refine ⟨(kernel q : Ab),X,e ≫ kernel.ι q,q,by simp,?_⟩
  have hk := Abelian.epiIsCokernelOfKernel (f := q) _ (kernelIsKernel q)
  exact ⟨isCokernelEpiComp hk e rfl⟩

private lemma equalZ (x y : Z.{u}) (h : x+x=y+y) : x = y := by
  apply ULift.ext
  have hd := congrArg ULift.down h
  change x.down+x.down = y.down+y.down at hd
  omega

private lemma good : IsIso (mon.μ.app Z.{u}) := by
  change IsIso (flatten Z.{u})
  refine ⟨⟨diag (Obj Z),?_,rfl⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨a,b⟩,h⟩
  have hab : a = b := Subtype.ext (Prod.ext
    (equalZ _ _ (congrArg (fun p : Obj Z => p.1.1) h))
    (equalZ _ _ (congrArg (fun p : Obj Z => p.1.2) h)))
  subst b
  rfl

private def mixed : Obj F₂.{u} := ⟨(0,⟨1⟩),by
  apply ULift.ext
  exact (by decide : (0 : ZMod 2)+0 = 1+1)⟩
private def extra : Obj (Obj F₂.{u}) := ⟨(mixed,0),by
  apply Subtype.ext
  apply Prod.ext rfl
  apply ULift.ext
  exact (by decide : (1 : ZMod 2)+1 = 0+0)⟩

private lemma bad : ¬ IsIso (mon.μ.app F₂.{u}) := by
  intro h
  have inj := (ConcreteCategory.bijective_of_isIso (mon.μ.app F₂.{u})).1
  have he : extra.{u} = 0 := inj (show flatten F₂ extra = flatten F₂ 0 by rfl)
  have hh := congrArg (fun p : Obj (Obj F₂.{u}) => p.1.1.1.2.down) he
  exact one_ne_zero (show (1 : ZMod 2) = 0 from hh)

private def red : Z.{u} ⟶ F₂.{u} :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Int.castRingHom (ZMod 2)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

private lemma nonexact : ¬ (PreservesFiniteLimits P.{u} ∧ PreservesFiniteColimits P.{u}) := by
  rintro ⟨_,hc⟩
  have : Epi red.{u} := (AddCommGrpCat.epi_iff_surjective _).mpr (fun x => by
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective x.down
    exact ⟨⟨n⟩,ULift.ext _ _ hn⟩)
  have sur := (AddCommGrpCat.epi_iff_surjective (P.map red.{u})).mp inferInstance
  obtain ⟨x,hx⟩ := sur mixed
  have hdiag := equalZ x.1.1 x.1.2 x.2
  have h₁ := congrArg (fun t : Obj F₂.{u} => t.1.1) hx
  have h₂ := congrArg (fun t : Obj F₂.{u} => t.1.2) hx
  change red x.1.1 = 0 at h₁
  change red x.1.2 = (⟨1⟩ : ULift (ZMod 2)) at h₂
  rw [hdiag,h₂] at h₁
  exact one_ne_zero (congrArg ULift.down h₁ : (1 : ZMod 2) = 0)

private lemma counter : type_of% @OMA.S_mo_265867.main.{u} := by
  intro Hclaim
  apply bad.{u}
  apply Hclaim Ab.{u} mon 1 (fun _ => Z.{u})
  · intro J _ _
    exact preserveShape J
  · intro I
    exact preserveShape (Discrete I)
  · exact nonexact
  · intro i
    exact ⟨projZ,fun J _ _ => compactZ J⟩
  · intro X
    obtain ⟨I₁,I₀,d,q,h,hq⟩ := presentation X
    exact ⟨I₁,I₀,fun _ => 0,fun _ => 0,d,q,h,hq⟩
  · exact fun _ => good

end
end OMA.Double

theorem OMA.solution : type_of% @OMA.S_mo_265867.main := by
  exact OMA.Double.counter
