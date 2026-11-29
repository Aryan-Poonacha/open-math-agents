import OMAStatements.S_mo_282119

open CategoryTheory CategoryTheory.Limits Opposite

namespace InternalSetProof
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

noncomputable def power (X : C) : FintypeCat.{0}ᵒᵖ ⥤ C where
  obj T := ∏ᶜ fun _ : T.unop => X
  map {S T} f := Pi.lift fun t : T.unop => Pi.π (fun _ : S.unop => X) (f.unop t)
  map_id T := by apply Pi.hom_ext; intro i; simp
  map_comp f g := by apply Pi.hom_ext; intro i; simp

noncomputable def coordIso (X : C) (A : Cᵒᵖ) :
    power X ⋙ coyoneda.obj A ≅
      (FintypeCat.incl ⋙ uliftFunctor.{v}).op ⋙ yoneda.obj (A.unop ⟶ X) := by
  refine NatIso.ofComponents (fun T => ?_) ?_
  · apply Equiv.toIso
    change (A.unop ⟶ ∏ᶜ fun _ : T.unop => X) ≃
      ((ULift.{v} T.unop : Type v) ⟶ (A.unop ⟶ X))
    exact {
      toFun := fun f => ↾fun i => f ≫ Pi.π (fun _ : T.unop => X) i.down
      invFun := fun g => Pi.lift fun i => g ⟨i⟩
      left_inv := fun f => by apply Pi.hom_ext; intro i; simp
      right_inv := fun g => by ext ⟨i⟩; simp
    }
  · intro S T f
    apply ConcreteCategory.hom_ext
    intro h
    change @Eq (ULift.{v} T.unop ⟶ (A.unop ⟶ X)) _ _
    apply ConcreteCategory.hom_ext
    rintro ⟨i⟩
    change (h ≫ Pi.lift (fun t : T.unop => Pi.π (fun _ : S.unop => X) (f.unop t))) ≫
      Pi.π (fun _ : T.unop => X) i = h ≫ Pi.π (fun _ : S.unop => X) (f.unop i)
    simp <;> rfl

theorem powerPreserves (X : C) : PreservesFiniteLimits (power X) := by
  have : PreservesFiniteColimits (FintypeCat.incl.{0} ⋙ uliftFunctor.{v,0}) :=
    comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (FintypeCat.incl.{0} ⋙ uliftFunctor.{v,0}).op :=
    preservesFiniteLimits_op _
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨coyonedaJointlyReflectsLimits _ _ (fun A => ?_)⟩
  have : PreservesLimit K (power X ⋙ coyoneda.obj A) :=
    preservesLimit_of_natIso K (coordIso X A).symm
  exact isLimitOfPreserves (power X ⋙ coyoneda.obj A) hc

def one : FintypeCat.{0}ᵒᵖ := op (FintypeCat.of Unit)

def proj (T : FintypeCat.{0}ᵒᵖ) (i : T.unop) : T ⟶ one :=
  (FintypeCat.homMk (X := FintypeCat.of Unit) (Y := T.unop) fun _ => i).op

def coordFan (T : FintypeCat.{0}ᵒᵖ) : Fan (fun _ : T.unop => one) :=
  Fan.mk T (proj T)

def coordLimit (T : FintypeCat.{0}ᵒᵖ) : IsLimit (coordFan T) := by
  refine Fan.IsLimit.mk _ (fun s : Fan (fun _ : T.unop => one) => (FintypeCat.homMk (X := T.unop) (Y := s.pt.unop)
    fun i => (s.proj i).unop ()).op) ?_ ?_
  · intro s i
    apply Quiver.Hom.unop_inj
    exact FintypeCat.hom_ext _ _ (fun ⟨⟩ => rfl)
  · intro s m hm
    apply Quiver.Hom.unop_inj
    apply FintypeCat.hom_ext
    intro i
    exact congrArg (fun k : s.pt ⟶ one => k.unop ()) (hm i)

noncomputable def modelLimit (F : FintypeCat.{0}ᵒᵖ ⥤ C) [PreservesFiniteLimits F]
    (T : FintypeCat.{0}ᵒᵖ) :
    IsLimit (Fan.mk (F.obj T) (fun i : T.unop => F.map (proj T i))) :=
  isLimitFanMkObjOfIsLimit F (fun _ : T.unop => one) (proj T) (coordLimit T)

noncomputable def extend {F G : FintypeCat.{0}ᵒᵖ ⥤ C} [PreservesFiniteLimits G]
    (h : F.obj one ⟶ G.obj one) : F ⟶ G where
  app T := Fan.IsLimit.lift (modelLimit G T) (fun i => F.map (proj T i) ≫ h)
  naturality {S T} f := by
    apply Fan.IsLimit.hom_ext (modelLimit G T)
    intro i
    have eqn : f ≫ proj T i = proj S (f.unop i) := rfl
    have leg (U : FintypeCat.{0}ᵒᵖ) (k : U.unop) :
        Fan.IsLimit.lift (modelLimit G U) (fun j => F.map (proj U j) ≫ h) ≫
          G.map (proj U k) = F.map (proj U k) ≫ h :=
      Fan.IsLimit.fac (modelLimit G U) _ k
    change (_ ≫ _) ≫ G.map (proj T i) = (_ ≫ _) ≫ G.map (proj T i)
    rw [Category.assoc, leg, ← Category.assoc, ← F.map_comp, eqn,
      Category.assoc, ← G.map_comp, eqn, leg]

theorem extend_one {F G : FintypeCat.{0}ᵒᵖ ⥤ C} [PreservesFiniteLimits G]
    (h : F.obj one ⟶ G.obj one) : (extend h).app one = h := by
  have e : proj one () = 𝟙 one := rfl
  have fac := Fan.IsLimit.fac (modelLimit G one) (fun i => F.map (proj one i) ≫ h) ()
  change (extend h).app one ≫ G.map (proj one ()) = F.map (proj one ()) ≫ h at fac
  rw [e, G.map_id, F.map_id, Category.comp_id, Category.id_comp] at fac
  exact fac

abbrev models (C : Type u) [Category.{v} C] :=
  ObjectProperty.FullSubcategory (fun F : FintypeCat.{0}ᵒᵖ ⥤ C => PreservesFiniteLimits F)

def evalOne (C : Type u) [Category.{v} C] : models C ⥤ C where
  obj F := F.obj.obj one
  map h := h.hom.app one

theorem evalEquiv : (evalOne C).IsEquivalence := by
  have : (evalOne C).Faithful := ⟨by
    intro F G a b eqn
    have : PreservesFiniteLimits G.obj := G.property
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext T
    apply Fan.IsLimit.hom_ext (modelLimit G.obj T)
    intro i
    change a.hom.app T ≫ G.obj.map (proj T i) = b.hom.app T ≫ G.obj.map (proj T i)
    change a.hom.app one = b.hom.app one at eqn
    rw [← a.hom.naturality, ← b.hom.naturality, eqn]⟩
  have : (evalOne C).Full := ⟨by
    intro F G h
    have : PreservesFiniteLimits G.obj := G.property
    exact ⟨ObjectProperty.homMk (extend h), extend_one h⟩⟩
  have : (evalOne C).EssSurj := ⟨fun X =>
    ⟨⟨power X, powerPreserves X⟩, ⟨productUniqueIso (fun _ : Unit => X)⟩⟩⟩
  exact {}

end InternalSetProof

theorem OMA.solution : type_of% @OMA.S_mo_282119.main := by
  intro C _ _
  have := InternalSetProof.evalEquiv (C := C)
  exact ⟨(InternalSetProof.evalOne C).asEquivalence⟩
