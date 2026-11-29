import OMAStatements.S_mo_397175

open OMA.S_mo_397175

theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD duality
  have ht : Continuous (fun V : unitaries d => tensorPower k V.val) := by
    apply continuous_matrix
    intro a b
    exact continuous_finsetProd Finset.univ fun r _ =>
      continuous_subtype_val.matrix_elem (a r) (b r)
  constructor
  · intro h
    apply duality.mp
    have hc : IsClosed {V : unitaries d | Commute A (tensorPower k V.val)} :=
      isClosed_eq (continuous_const.mul ht) (ht.mul continuous_const)
    exact fun V => closure_minimal (fun x hx => h x hx) hc (hD V)
  · intro h V _
    exact duality.mpr h V
