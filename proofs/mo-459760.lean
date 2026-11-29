import OMAStatements.S_mo_459760

open CategoryTheory Opposite OMA.S_mo_459760 Simplicial

theorem OMA.solution : type_of% @OMA.S_mo_459760.main := by
  intro G inst
  let shape : Simplices G ⥤ SimplexCategory := (CategoryOfElements.π (nerve (SingleObj G))).leftOp
  let M := shape ⋙ forget SimplexCategory ⋙ ModuleCat.free ℤ
  let v (n : ℕ) : Simplices G := op ((nerve (SingleObj G)).elementsMk (op ⦋n⦌)
    ((Functor.const (Fin (n+1))).obj (SingleObj.star G)))
  refine ⟨M,?_⟩
  rintro A ⟨e⟩
  let i : M.obj (v 0) ≅ M.obj (v 1) := (e.app (v 0)) ≪≫ (e.app (v 1)).symm
  have hr := i.toLinearEquiv.finrank_eq
  change Module.finrank ℤ (Fin (0+1) →₀ ℤ) = Module.finrank ℤ (Fin (1+1) →₀ ℤ) at hr
  simp at hr
