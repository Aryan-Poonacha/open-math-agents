import OMAStatements.S_mo_235418

theorem OMA.solution : type_of% @OMA.S_mo_235418.main := by
  intro R1 R2 R3 _ _ _ _ _ _ _ _ _ _ h12 h23 alg12 alg23
  exact Algebra.IsAlgebraic.trans R1 R2 R3
