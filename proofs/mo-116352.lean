import OMAStatements.S_mo_116352

open RingTheory.Sequence

theorem OMA.solution : type_of% @OMA.S_mo_116352.main := by
  intro k _ N fs f _ hX
  refine ⟨((isWeaklyRegular_append_iff _ fs [f]).mp hX.toIsWeaklyRegular).1, ?_⟩
  intro heq
  apply hX.top_ne_smul
  rw [Ideal.ofList_append,Submodule.sup_smul]
  exact (top_unique (heq.le.trans le_sup_left)).symm
