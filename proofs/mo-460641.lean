import OMAStatements.S_mo_460641

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_460641.main := by
  intro X Y f _ _ η hη _
  have hd : Dense (f ⁻¹' ({η} : Set Y)) := by
    intro x
    have hs : η ⤳ f x := hη.specializes (Set.mem_univ _)
    obtain ⟨z, hzx, hz⟩ := Flat.generalizingMap f hs
    exact hzx.mem_closed isClosed_closure (subset_closure (show f z ∈ ({η} : Set Y) from hz))
  dsimp only
  rw [hd.closure_eq]
  simp
  intro hempty
  exact Set.not_nonempty_empty hempty.nonempty
