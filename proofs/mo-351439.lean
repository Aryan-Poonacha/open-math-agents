import OMAStatements.S_mo_351439

theorem OMA.solution : type_of% @OMA.S_mo_351439.main := by
  intro K _
  let : LieRing (Matrix (Fin 2) (Fin 2) K) := LieRing.ofAssociativeRing
  let D : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 0 1
  let N : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1
  have hDN : ⁅D, N⁆ = N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, N, Ring.lie_def, Matrix.mul_apply, Matrix.single]
  have hn : N ≠ 0 := by
    intro h
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 1) h
    simp [N, Matrix.single] at e
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    let φ := FreeLieAlgebra.lift K (![D,D,N,D] : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    have e := congrArg φ h
    apply hn
    simpa [φ, LieHom.map_lie, hDN] using e
  · intro k h
    let φ := FreeLieAlgebra.lift K (![D,D,D,N] : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    have e := congrArg φ h
    apply hn
    simpa [φ, LieHom.map_lie, hDN] using e.symm
