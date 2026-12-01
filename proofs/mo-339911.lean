import OMAStatements.S_mo_339911

namespace DiamondExample

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

abbrev L := Set Bool

abbrev cof : CategoryWithCofibrations L := ⟨fun {X Y} _ => X = Y ∨ Y = ⊤⟩
abbrev fib : CategoryWithFibrations L := ⟨fun {_ _} _ => True⟩
abbrev weak : CategoryWithWeakEquivalences L := ⟨fun {X Y} _ => X = ⊤ ↔ Y = ⊤⟩

theorem retracts (W : MorphismProperty L) : W.IsStableUnderRetracts where
  of_retract {X Y Z T f g} h hg := by
    obtain rfl : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    obtain rfl : Y = T := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    rwa [Subsingleton.elim f g]

theorem lifts {A B X Y : L} (i : A ⟶ B) (p : X ⟶ Y)
    (h : A ≤ X → B ≤ Y → B ≤ X) : HasLiftingProperty i p where
  sq_hasLift {f g} _sq :=
    ⟨⟨⟨homOfLE (h (leOfHom f) (leOfHom g)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

noncomputable abbrev model : ModelCategory L := by
  letI := cof
  letI := fib
  letI := weak
  exact {
    cm2 := {
      comp_mem := by
        intro X Y Z f g hf hg
        exact Iff.trans (a := X = ⊤) (b := Y = ⊤) (c := Z = ⊤) hf hg
      of_postcomp := by
        intro X Y Z f g hg hfg
        exact Iff.trans (a := X = ⊤) (b := Z = ⊤) (c := Y = ⊤) hfg (Iff.symm hg)
      of_precomp := by
        intro X Y Z f g hf hfg
        exact Iff.trans (a := Y = ⊤) (b := X = ⊤) (c := Z = ⊤) (Iff.symm hf) hfg }
    cm3a := retracts _
    cm3b := retracts _
    cm3c := retracts _
    cm4a := by
      intro A B X Y i p hi he _
      have hc : A = B ∨ B = ⊤ := hi.mem
      have hw : A = ⊤ ↔ B = ⊤ := he.mem
      have eq : A = B := hc.elim id (fun h => (hw.mpr h).trans h.symm)
      exact lifts i p (fun h _ => eq ▸ h)
    cm4b := by
      intro A B X Y i p hi _ he
      have hc : A = B ∨ B = ⊤ := hi.mem
      have hw : X = ⊤ ↔ Y = ⊤ := he.mem
      apply lifts
      intro ax bY
      rcases hc with rfl | rfl
      · exact ax
      · rw [hw.mpr (top_unique bY)]
    cm5a := ⟨fun {X Y} f => by
      exact ⟨{ Z := X, i := 𝟙 X, p := f, fac := Subsingleton.elim _ _,
               hi := ⟨Or.inl rfl, Iff.rfl⟩, hp := trivial }⟩⟩
    cm5b := ⟨fun {X Y} f => by
      by_cases h : Y = ⊤
      · exact ⟨{ Z := Y, i := f, p := 𝟙 Y, fac := Subsingleton.elim _ _,
                 hi := Or.inr h, hp := ⟨trivial, Iff.rfl⟩ }⟩
      · have hx : X ≠ ⊤ := fun he => h (top_unique (he ▸ leOfHom f))
        exact ⟨{ Z := X, i := 𝟙 X, p := f, fac := Subsingleton.elim _ _,
                 hi := Or.inl rfl, hp := ⟨trivial, iff_of_false hx h⟩ }⟩⟩
  }

universe u v

theorem counterexample : type_of% @OMA.S_mo_339911.main.{u,v} := by
  classical
  intro all
  let := model
  let C := ULiftHom.{v} (ULift.{u} L)
  let e : L ≌ C := ULiftHomULiftCategory.equiv.{v,u} L
  let F := e.inverse
  let : CategoryWithFibrations C := ⟨(fibrations L).inverseImage F⟩
  let : CategoryWithCofibrations C := ⟨(cofibrations L).inverseImage F⟩
  let : CategoryWithWeakEquivalences C := ⟨(weakEquivalences L).inverseImage F⟩
  let : ModelCategory C := ModelCategory.transport e.symm rfl rfl rfl
  let left : L := {false}
  let right : L := {true}
  let A := e.functor.obj (⊥ : L)
  let B := e.functor.obj left
  let D := e.functor.obj right
  let f : A ⟶ B := e.functor.map (homOfLE bot_le)
  let g : A ⟶ D := e.functor.map (homOfLE bot_le)
  obtain ⟨P,i,j,_,A',B',D',f',g',a,b,d,_,hf,hg,_,_,_,_,_,R,s,t,h,hpo,_,_,hw⟩ :=
    all C A B D f g
  have p : F.obj P = ⊤ := by
    apply top_unique
    intro x _
    have hl : left ≤ F.obj P := leOfHom (F.map i)
    have hr : right ≤ F.obj P := leOfHom (F.map j)
    cases x
    · exact hl (Set.mem_singleton false)
    · exact hr (Set.mem_singleton true)
  have a0 : F.obj A' = ⊥ := bot_unique (leOfHom (F.map a))
  have left_ne : left ≠ ⊤ := by
    intro h
    have : true ∈ left := h ▸ Set.mem_univ true
    simp [left] at this
  have right_ne : right ≠ ⊤ := by
    intro h
    have : false ∈ right := h ▸ Set.mem_univ false
    simp [right] at this
  have proper {X : C} {S : L} (q : X ⟶ e.functor.obj S) (hs : S ≠ ⊤) : F.obj X ≠ ⊤ := by
    have le : F.obj X ≤ S := leOfHom (F.map q)
    intro eq
    exact hs (top_unique (eq ▸ le))
  change F.obj A' = F.obj B' ∨ F.obj B' = ⊤ at hf
  change F.obj A' = F.obj D' ∨ F.obj D' = ⊤ at hg
  have b0 : F.obj B' = ⊥ := (hf.resolve_right (proper b left_ne)).symm.trans a0
  have d0 : F.obj D' = ⊥ := (hg.resolve_right (proper d right_ne)).symm.trans a0
  have po := IsPushout.map F hpo
  have r0 : F.obj R = ⊥ := bot_unique (leOfHom
    (po.desc (homOfLE b0.le) (homOfLE d0.le) (Subsingleton.elim _ _)))
  change F.obj R = ⊤ ↔ F.obj P = ⊤ at hw
  exact bot_ne_top (r0.symm.trans (hw.mpr p))

end DiamondExample

theorem OMA.solution : type_of% @OMA.S_mo_339911.main := by
  exact DiamondExample.counterexample
