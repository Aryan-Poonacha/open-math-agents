import OMAStatements.S_mo_196447

open OMA.S_mo_196447

theorem OMA.solution : type_of% @OMA.S_mo_196447.main := by
  convert isOpen_univ (X := ℝ × ℝ) using 1
  apply Set.eq_univ_of_forall
  rintro ⟨a,b⟩
  let c := b-a
  let e : ℝ ≃ ℝ :=
    { toFun := fun x => x+c
      invFun := fun y => y-c
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _ }
  let g : Bisection := ⟨e.toPartialEquiv, isOpen_univ, rfl,
    (contDiff_id.add contDiff_const).contDiffOn, (contDiff_id.sub contDiff_const).contDiffOn⟩
  have ha : a ∈ g.1.source ∩ g.1.source := ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨g,g, Relation.TransGen.single ⟨a,ha,rfl⟩, a,ha, ?_⟩
  exact Prod.ext rfl (show a + (b - a) = b by ring)
