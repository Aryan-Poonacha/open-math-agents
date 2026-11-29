import OMAStatements.S_mo_424794

open CategoryTheory MonoidalCategory Opposite

private abbrev Obj := ZMod 2
private abbrev Arr (X Y : Obj) := {_v : ZMod 2 // X = Y}

private abbrev finiteCategory : Category.{0} Obj where
  Hom := Arr
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.val + g.val, f.property.trans g.property⟩
  id_comp f := Subtype.ext (zero_add f.val)
  comp_id f := Subtype.ext (add_zero f.val)
  assoc f g h := Subtype.ext (add_assoc f.val g.val h.val)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424794.main) := by
  intro universal
  let := finiteCategory
  let iso {x y : Obj} (h : x = y) : x ≅ y :=
    { hom := ⟨0, h⟩
      inv := ⟨0, h.symm⟩
      hom_inv_id := Subtype.ext (zero_add 0)
      inv_hom_id := Subtype.ext (zero_add 0) }
  let mon : MonoidalCategory Obj := {
    tensorObj := (· + ·)
    whiskerLeft := fun X _ _ f => ⟨f.val, congrArg (X + ·) f.property⟩
    whiskerRight := fun f Y => ⟨f.val, congrArg (· + Y) f.property⟩
    tensorHom := fun f g => ⟨f.val + g.val, congrArg₂ (· + ·) f.property g.property⟩
    tensorUnit := 0
    associator := fun X Y Z => iso (add_assoc X Y Z)
    leftUnitor := fun X => iso (zero_add X)
    rightUnitor := fun X => iso (add_zero X)
    tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun _ _ => Subtype.ext (zero_add 0)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      apply Subtype.ext
      change (f₁.val + f₂.val) + (g₁.val + g₂.val) = (f₁.val + g₁.val) + (f₂.val + g₂.val)
      abel
    whiskerLeft_id := fun _ _ => rfl
    id_whiskerRight := fun _ _ => rfl
    associator_naturality := fun f g h => by
      apply Subtype.ext
      change (f.val + g.val + h.val) + 0 = 0 + (f.val + (g.val + h.val))
      abel
    leftUnitor_naturality := fun f => Subtype.ext ((add_zero f.val).trans (zero_add f.val).symm)
    rightUnitor_naturality := fun f => Subtype.ext ((add_zero f.val).trans (zero_add f.val).symm)
    pentagon := fun _ _ _ _ => rfl
    triangle := fun _ _ => rfl }
  let S : Objᵒᵖ ⥤ Obj := {
    obj := fun x => x.unop
    map := fun f => ⟨f.unop.val, f.unop.property.symm⟩
    map_id := fun _ => rfl
    map_comp := fun f g => Subtype.ext (add_comm g.unop.val f.unop.val) }
  let T : Obj ⥤ Objᵒᵖ := {
    obj := op
    map := fun {X Y} f => Quiver.Hom.op (⟨f.val, f.property.symm⟩ : Arr Y X)
    map_id := fun _ => rfl
    map_comp := fun f g => Quiver.Hom.unop_inj (Subtype.ext (add_comm f.val g.val)) }
  have hTS : T ⋙ S = 𝟭 Obj := rfl
  have hST : S ⋙ T = 𝟭 Objᵒᵖ := rfl
  have transport {X Y : Obj} (h : X = Y) : (eqToHom h : X ⟶ Y).val = 0 := by
    subst Y
    rfl
  have hα (X Y Z : Obj) : ∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z),
      (α_ X Y Z).hom = eqToHom h :=
    ⟨add_assoc X Y Z, Subtype.ext (transport _).symm⟩
  have flip : ∀ x y z : Obj, x + y = z ↔ x = y + z := by decide
  have twice : ∀ a x : Obj, a+x+x = a := by decide
  let φ (X Y Z : Obj) : (X ⊗ Y ⟶ S.obj (op Z)) ≃ (X ⟶ S.obj (op (Y ⊗ Z))) := {
    toFun := fun f => ⟨f.val + X, (flip X Y Z).mp f.property⟩
    invFun := fun f => ⟨f.val + X, (flip X Y Z).mpr f.property⟩
    left_inv := fun f => Subtype.ext (twice f.val X)
    right_inv := fun f => Subtype.ext (twice f.val X) }
  specialize universal Obj S T hTS hST hα φ
  have h := universal (by
      intro X X' Y Z x f
      apply Subtype.ext
      change (x.val + f.val) + X' = x.val + (f.val + X)
      exact (congrArg ((x.val + f.val) + ·) x.property).trans (add_assoc _ _ _)) (by
      intro X Y Y' Z y f
      apply Subtype.ext
      change (y.val + f.val) + X = (f.val + X) + y.val
      abel) (by
      intro X Y Z Z' z f
      apply Subtype.ext
      change (f.val + z.val) + X = (f.val + X) + z.val
      abel) 1 0
  obtain ⟨hobj, heq⟩ := h
  have he := congrArg Subtype.val heq
  change (0 : Obj) + (0 + 1) =
    (((0 + (eqToHom rfl : (0 : Obj) ⟶ 0).val) + 0) + 0) + (eqToHom hobj).val at he
  simp only [transport, zero_add, add_zero] at he
  exact one_ne_zero he
