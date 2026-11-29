import OMAStatements.S_mo_191677

open CategoryTheory Opposite

namespace OMA.P_mo_191677

/-- The retraction `s(P) = P(1) × P(0)` of the Yoneda embedding of `Type`. -/
def sF : (Typeᵒᵖ ⥤ Type) ⥤ Type where
  obj P := P.obj (op PUnit) × P.obj (op PEmpty)
  map α := TypeCat.ofHom fun x => (α.app _ x.1, α.app _ x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(PUnit ⟶ X) × (PEmpty ⟶ X) ≃ X`. -/
def evalEquiv (X : Type) : (PUnit ⟶ X) × (PEmpty ⟶ X) ≃ X where
  toFun p := p.1 PUnit.unit
  invFun x := (TypeCat.ofHom fun _ => x, TypeCat.ofHom fun e => PEmpty.elim e)
  left_inv p := by
    obtain ⟨f, g⟩ := p
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.hom_ext _ _ fun u => rfl
    · exact ConcreteCategory.hom_ext _ _ fun e => e.elim
  right_inv x := rfl

/-- The natural isomorphism `yoneda ⋙ sF ≅ 𝟭 Type`. -/
def phiIso : yoneda ⋙ sF ≅ 𝟭 Type :=
  NatIso.ofComponents (fun X => (evalEquiv X).toIso)
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The terminal presheaf. -/
def K : Typeᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- The constant presheaf with value `Bool`. -/
def B : Typeᵒᵖ ⥤ Type := (Functor.const _).obj Bool

/-- The two coproduct injections `K ⟶ B`. -/
def ι (b : Bool) : K ⟶ B where
  app _ := TypeCat.ofHom fun _ => b
  naturality _ _ _ := rfl

theorem not_adj (adj : sF ⊣ yoneda) : False := by
  let f : sF.obj B ⟶ Bool := TypeCat.ofHom fun x => (x.1 : Bool)
  let g : sF.obj B ⟶ Bool := TypeCat.ofHom fun x => (x.2 : Bool)
  have hb : ∀ b : Bool, sF.map (ι b) ≫ f = sF.map (ι b) ≫ g := fun b => rfl
  have ht : ∀ b : Bool, ι b ≫ adj.homEquiv _ _ f = ι b ≫ adj.homEquiv _ _ g := by
    intro b
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, hb b]
  have heq : adj.homEquiv _ _ f = adj.homEquiv _ _ g := by
    refine NatTrans.ext (funext fun A => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact congr_arg (fun t : K ⟶ yoneda.obj Bool => t.app A PUnit.unit) (ht y)
  have hfg : f = g := (adj.homEquiv _ _).injective heq
  have := congr_arg (fun t : sF.obj B ⟶ Bool => t ((false, true) : Bool × Bool)) hfg
  exact Bool.false_ne_true this

end OMA.P_mo_191677

open OMA.P_mo_191677 in
theorem OMA.solution : type_of% @OMA.S_mo_191677.main :=
  ⟨Type, inferInstance, sF, phiIso, fun ⟨adj, _⟩ => not_adj adj⟩
