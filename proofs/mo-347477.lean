import OMAStatements.S_mo_347477

open CategoryTheory

namespace SplitBranches

inductive Obj where
  | point (b : Bool)
  | pair (b : Bool)
  | tip

open Obj

def place : Obj → Option Bool
  | point b | pair b => some b
  | tip => none

abbrev size : Obj → ℕ
  | point _ => 1
  | _ => 2

instance : SmallCategory Obj where
  Hom x y := {f : Fin (size x) → Fin (size y) // place x = place y ∨ place y = none}
  id _ := ⟨id,Or.inl rfl⟩
  comp f g := ⟨g.val ∘ f.val,by
    rcases g.property with h | h
    · simpa [← h] using f.property
    · exact Or.inr h⟩

def underlying : Obj ⥤ Type where
  obj x := Fin (size x)
  map f := TypeCat.ofHom f.val

abbrev W := (MorphismProperty.isomorphisms (Type)).inverseImage underlying

lemma saturated {x y : Obj} (f : x ⟶ y) : W f ↔ IsIso (W.Q.map f) := by
  refine ⟨W.Q_inverts f,fun hf => ?_⟩
  have hu : W.IsInvertedBy underlying := fun _ _ _ h => h
  let F := Localization.Construction.lift underlying hu
  have h : IsIso ((W.Q ⋙ F).map f) := F.map_isIso (W.Q.map f)
  change IsIso (underlying.map f)
  exact (NatIso.isIso_map_iff (eqToIso (Localization.Construction.fac underlying hu)) f).mp h

def up (b : Bool) : pair b ⟶ tip := ⟨id,Or.inr rfl⟩
def inc (b : Bool) : point b ⟶ pair b := ⟨fun _ => 0,Or.inl rfl⟩
def ret (b : Bool) : pair b ⟶ point b := ⟨fun _ => 0,Or.inl rfl⟩
def e : tip ⟶ tip := ⟨fun _ => 0,Or.inl rfl⟩

def ui (b : Bool) : W.Q.obj (pair b) ≅ W.Q.obj tip :=
  Localization.Construction.wIso (up b) (show IsIso (𝟙 (Fin 2)) by infer_instance)

noncomputable def into (b : Bool) := W.Q.map (inc b) ≫ (ui b).hom
noncomputable def back (b : Bool) := (ui b).inv ≫ W.Q.map (ret b)

lemma along (b : Bool) : into b ≫ back b = 𝟙 _ := by
  have h : inc b ≫ ret b = 𝟙 _ := Subtype.ext (funext fun _ => Subsingleton.elim _ _)
  simp [into,back,← Functor.map_comp,h]

lemma across (b : Bool) : back b ≫ into b = W.Q.map e := by
  have h : (ret b ≫ inc b) ≫ up b = up b ≫ e := rfl
  apply (cancel_epi (ui b).hom).mp
  simp only [back,into,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  change (W.Q.map (ret b) ≫ W.Q.map (inc b)) ≫ W.Q.map (up b) = W.Q.map (up b) ≫ W.Q.map e
  simp only [← Functor.map_comp,h]

lemma roundtrip (a b : Bool) : (into a ≫ back b) ≫ (into b ≫ back a) = 𝟙 _ := by
  calc
    _ = into a ≫ (back b ≫ into b) ≫ back a := by simp [Category.assoc]
    _ = into a ≫ (back a ≫ into a) ≫ back a := by rw [across,across]
    _ = (into a ≫ back a) ≫ (into a ≫ back a) := by simp [Category.assoc]
    _ = _ := by simp [along]

def flag : Obj → Bool
  | point b => b
  | _ => false

lemma flag_eq {x y : Obj} (f : x ⟶ y) (hf : W f) : flag x = flag y := by
  have hb : Function.Bijective f.val := (CategoryTheory.isIso_iff_bijective _).mp hf
  have hc : size x = size y := by simpa using Fintype.card_congr (Equiv.ofBijective _ hb)
  have step : ∀ i j : Obj, (place i = place j ∨ place j = none) → size i = size j → flag i = flag j := by
    intro i j
    cases i <;> cases j <;> simp [place,size,flag]
  exact step x y f.property hc

def color : WideSubcategory W ⥤ Discrete Bool where
  obj x := ⟨flag x.obj⟩
  map f := Discrete.eqToHom (flag_eq f.hom f.property)

lemma missing : IsEmpty ((⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨point true⟩ ⟶
      (⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨point false⟩) := by
  constructor
  intro f
  have h : (⊤ : MorphismProperty (WideSubcategory W)).IsInvertedBy color :=
    fun _ _ _ _ => inferInstance
  have hh := Discrete.eq_of_hom ((Localization.Construction.lift color h).map f)
  exact Bool.noConfusion (show true = false from hh)

end SplitBranches

open SplitBranches in
theorem OMA.solution : type_of% @OMA.S_mo_347477.main := by
  refine ⟨Obj,inferInstance,W,inferInstance,Obj.point true,Obj.point false,
    fun _ _ f => saturated f,⟨?_⟩,missing⟩
  exact ⟨into true ≫ back false,into false ≫ back true,roundtrip _ _,roundtrip _ _⟩
