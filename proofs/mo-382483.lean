import OMAStatements.S_mo_382483

namespace OMA.P_mo_382483

/-- The densities at the two leaves and at the centre of a three-state star. -/
noncomputable def gL (t : ℝ) : ℝ :=
  1 + 5 / 7432 * Real.exp (-(201 * t)) - 7035 / 7432 * Real.exp (-t)

noncomputable def gC (t : ℝ) : ℝ := 1 - 125 / 929 * Real.exp (-(201 * t))

noncomputable def gR (t : ℝ) : ℝ :=
  1 + 5 / 7432 * Real.exp (-(201 * t)) + 7035 / 7432 * Real.exp (-t)

theorem hasDerivAt_s (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(201 * t))) (-(201 * Real.exp (-(201 * t)))) t := by
  have h : HasDerivAt (fun t : ℝ => -(201 * t)) (-(201 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 201).neg
  convert h.exp using 1
  ring

theorem hasDerivAt_r (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
  convert h.exp using 1
  ring

theorem hasDerivAt_gL (t : ℝ) : HasDerivAt gL (gC t - gL t) t := by
  have h := (((hasDerivAt_s t).const_mul (5 / 7432 : ℝ)).const_add 1).sub
    ((hasDerivAt_r t).const_mul (7035 / 7432 : ℝ))
  refine (show HasDerivAt gL _ t from h).congr_deriv ?_
  unfold gC gL
  ring

theorem hasDerivAt_gC (t : ℝ) : HasDerivAt gC (100 * (gL t + gR t - 2 * gC t)) t := by
  have h := ((hasDerivAt_s t).const_mul (125 / 929 : ℝ)).const_sub 1
  refine (show HasDerivAt gC _ t from h).congr_deriv ?_
  unfold gC gL gR
  ring

theorem hasDerivAt_gR (t : ℝ) : HasDerivAt gR (gC t - gR t) t := by
  have h := (((hasDerivAt_s t).const_mul (5 / 7432 : ℝ)).const_add 1).add
    ((hasDerivAt_r t).const_mul (7035 / 7432 : ℝ))
  refine (show HasDerivAt gR _ t from h).congr_deriv ?_
  unfold gC gR
  ring

theorem gL_zero : gL 0 = 201 / 3716 := by
  unfold gL
  norm_num

theorem gC_zero : gC 0 = 16 * (201 / 3716) := by
  unfold gC
  norm_num

theorem gR_zero : gR 0 = 36 * (201 / 3716) := by
  unfold gR
  norm_num

/-- The rates: leaves `0` and `2` jump to the centre `1` at rate `1`, the centre jumps to each
leaf at rate `100`. -/
def rate : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![100, 0, 100], ![0, 1, 0]]

/-- The reversible probability measure. -/
noncomputable def stat : Fin 3 → ℝ := ![100 / 201, 1 / 201, 100 / 201]

/-- The law of the chain at time `t`. -/
noncomputable def law (t : ℝ) : Fin 3 → ℝ :=
  ![100 / 201 * gL t, 1 / 201 * gC t, 100 / 201 * gR t]

/-- The part of the Dirichlet form that depends on time. -/
noncomputable def en (t : ℝ) : ℝ :=
  (√(gC t) - √(gL t)) * (√(gC t) - √(gL t)) + (√(gR t) - √(gC t)) * (√(gR t) - √(gC t))

theorem dirichlet_eq (t : ℝ) :
    (∑ x, ∑ y, rate x y * (√(law t y / stat y) - √(law t x / stat x)) ^ 2 * stat x)
      = 200 / 201 * en t := by
  have e0 : (100 / 201 * gL t) / (100 / 201) = gL t := by field_simp
  have e1 : (1 / 201 * gC t) / (1 / 201) = gC t := by field_simp
  have e2 : (100 / 201 * gR t) / (100 / 201) = gR t := by field_simp
  simp only [Fin.sum_univ_three, rate, stat, law, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e0, e1, e2]
  unfold en
  ring

/-- The time derivative of the Dirichlet form at time zero is positive. -/
theorem en_deriv : ∃ d : ℝ, 0 < d ∧ HasDerivAt en d 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = √(201 / 3716) := ⟨_, rfl⟩
  have hwpos : 0 < w := by
    rw [hw]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hL : √(gL 0) = w := by rw [gL_zero, hw]
  have hC : √(gC 0) = 4 * w := by
    rw [gC_zero, hw, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hR : √(gR 0) = 6 * w := by
    rw [gR_zero, hw, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have dL := (hasDerivAt_gL 0).sqrt (by rw [gL_zero]; norm_num)
  have dC := (hasDerivAt_gC 0).sqrt (by rw [gC_zero]; norm_num)
  have dR := (hasDerivAt_gR 0).sqrt (by rw [gR_zero]; norm_num)
  have du := dC.sub dL
  have dv := dR.sub dC
  have dE := (du.mul du).add (dv.mul dv)
  refine ⟨_, ?_, dE⟩
  simp only [Pi.sub_apply]
  rw [hL, hC, hR, gL_zero, gC_zero, gR_zero]
  have hw' : w ≠ 0 := hwpos.ne'
  have key : (100 * (201 / 3716 + 36 * (201 / 3716) - 2 * (16 * (201 / 3716))) / (2 * (4 * w)) -
      (16 * (201 / 3716) - 201 / 3716) / (2 * w)) * (4 * w - w) +
      (4 * w - w) * (100 * (201 / 3716 + 36 * (201 / 3716) - 2 * (16 * (201 / 3716))) / (2 * (4 * w)) -
      (16 * (201 / 3716) - 201 / 3716) / (2 * w)) +
      (((16 * (201 / 3716) - 36 * (201 / 3716)) / (2 * (6 * w)) -
      100 * (201 / 3716 + 36 * (201 / 3716) - 2 * (16 * (201 / 3716))) / (2 * (4 * w))) * (6 * w - 4 * w) +
      (6 * w - 4 * w) * ((16 * (201 / 3716) - 36 * (201 / 3716)) / (2 * (6 * w)) -
      100 * (201 / 3716 + 36 * (201 / 3716) - 2 * (16 * (201 / 3716))) / (2 * (4 * w)))) = 3685 / 929 := by
    field_simp
    ring
  rw [key]
  norm_num

theorem irred (x y : Fin 3) : Relation.ReflTransGen (fun i j => 0 < rate i j) x y := by
  have h01 : (fun i j => 0 < rate i j) 0 1 := by simp [rate]
  have h21 : (fun i j => 0 < rate i j) 2 1 := by simp [rate]
  have h10 : (fun i j => 0 < rate i j) 1 0 := by simp [rate]
  have h12 : (fun i j => 0 < rate i j) 1 2 := by simp [rate]
  have hto : ∀ x : Fin 3, Relation.ReflTransGen (fun i j => 0 < rate i j) x 1 := by
    intro x
    fin_cases x
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h21
  have hfrom : ∀ y : Fin 3, Relation.ReflTransGen (fun i j => 0 < rate i j) 1 y := by
    intro y
    fin_cases y
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h12
  exact (hto x).trans (hfrom y)

theorem law_deriv0 (t : ℝ) : HasDerivWithinAt (fun s => law s 0)
    (∑ y, (law t y * rate y 0 - law t 0 * rate 0 y)) (Set.Ici 0) t := by
  have e : (∑ y, (law t y * rate y 0 - law t 0 * rate 0 y)) = 100 / 201 * (gC t - gL t) := by
    simp [Fin.sum_univ_three, rate, law]
    ring
  rw [e]
  exact ((hasDerivAt_gL t).const_mul (100 / 201 : ℝ)).hasDerivWithinAt

theorem law_deriv1 (t : ℝ) : HasDerivWithinAt (fun s => law s 1)
    (∑ y, (law t y * rate y 1 - law t 1 * rate 1 y)) (Set.Ici 0) t := by
  have e : (∑ y, (law t y * rate y 1 - law t 1 * rate 1 y))
      = 1 / 201 * (100 * (gL t + gR t - 2 * gC t)) := by
    simp [Fin.sum_univ_three, rate, law]
    ring
  rw [e]
  exact ((hasDerivAt_gC t).const_mul (1 / 201 : ℝ)).hasDerivWithinAt

theorem law_deriv2 (t : ℝ) : HasDerivWithinAt (fun s => law s 2)
    (∑ y, (law t y * rate y 2 - law t 2 * rate 2 y)) (Set.Ici 0) t := by
  have e : (∑ y, (law t y * rate y 2 - law t 2 * rate 2 y)) = 100 / 201 * (gC t - gR t) := by
    simp [Fin.sum_univ_three, rate, law]
    ring
  rw [e]
  exact ((hasDerivAt_gR t).const_mul (100 / 201 : ℝ)).hasDerivWithinAt

end OMA.P_mo_382483

open OMA.P_mo_382483 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382483.main) := by
  intro hmain
  have hanti := hmain (Fin 3) rate stat law ?_ irred ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨d, hd, hE⟩ := en_deriv
    have hfun : (fun t => ∑ x, ∑ y, rate x y * (√(law t y / stat y) - √(law t x / stat x)) ^ 2 *
        stat x) = fun t => 200 / 201 * en t := funext dirichlet_eq
    rw [hfun] at hanti
    have h1 : HasDerivWithinAt (fun t => 200 / 201 * en t) (200 / 201 * d) (Set.Ici 0) 0 :=
      (hE.const_mul (200 / 201 : ℝ)).hasDerivWithinAt
    have h2 := hanti.derivWithin_nonpos (x := 0)
    rw [h1.derivWithin (uniqueDiffWithinAt_Ici 0)] at h2
    nlinarith
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [rate]
  · intro x
    fin_cases x <;> simp [stat]
  · simp only [Fin.sum_univ_three, stat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [rate, stat] <;> norm_num
  · intro x
    fin_cases x <;> simp [law, gL_zero, gC_zero, gR_zero] <;> norm_num
  · simp only [Fin.sum_univ_three, law, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, gL_zero, gC_zero, gR_zero]
    norm_num
  · intro t _ x
    fin_cases x
    · exact law_deriv0 t
    · exact law_deriv1 t
    · exact law_deriv2 t
