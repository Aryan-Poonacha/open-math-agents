import OMAStatements.S_mo_416182

open OMA.S_mo_416182
open Matrix

private theorem castDet (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) := by
  simp [toReal, det_fin_two]

private theorem castNeg (u : Mat ℤ) : toReal (-u) = -toReal u := by
  ext i j
  simp [toReal]

theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N _
  constructor
  · intro a b ha hb
    constructor
    · rintro ⟨u,hu,hd,rfl⟩
      exact ⟨1,u,one_ne_zero,Or.inl hu,hd,by simp⟩
    · rintro ⟨t,u,ht,hu,hd,eq⟩
      have dets := congrArg Matrix.det eq
      rw [hb, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, castDet, ha, mul_one] at dets
      rcases hu with hu | hu
      · rw [hu] at dets
        norm_num at dets
        have h : t = 1 ∨ t = -1 := by apply sq_eq_one_iff.mp; nlinarith
        rcases h with rfl | rfl
        · exact ⟨u,hu,hd,by simpa using eq⟩
        · refine ⟨-u, ?_, by simpa using hd, ?_⟩
          · simpa [det_fin_two] using hu
          · simpa [castNeg] using eq
      · rw [hu] at dets
        norm_num at dets
        nlinarith [sq_nonneg t]
  · intro b hb
    obtain ⟨u, hu, hd, hs, hpos⟩ :
        ∃ u : Mat ℤ, (u.det = 1 ∨ u.det = -1) ∧ (N : ℤ) ∣ u 1 0 ∧
          toReal u * toReal u = 1 ∧ 0 < (toReal u * b).det := by
      rcases lt_or_gt_of_ne hb with h | h
      · let u : Mat ℤ := !![-1, 0; 0, 1]
        have du : u.det = -1 := by norm_num [u, det_fin_two]
        refine ⟨u, Or.inr du, by simp [u], ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> norm_num [u, toReal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
        · rw [Matrix.det_mul, castDet, du]; simpa using h
      · refine ⟨1, Or.inl Matrix.det_one, by simp, ?_, ?_⟩
        · simp [toReal]
        · simpa [toReal] using h
    let t := Real.sqrt (toReal u * b).det
    have ht : t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have ht2 : t ^ 2 = (toReal u * b).det := Real.sq_sqrt hpos.le
    refine ⟨t⁻¹ • (toReal u * b), ?_, t, u, ht, hu, hd, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, ← ht2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht)]
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hs, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
