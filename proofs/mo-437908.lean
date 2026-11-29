import OMAStatements.S_mo_437908

open OMA.S_mo_437908 ContinuousLinearMap

namespace QuasiUnitaryExample

abbrev X := ℂ × ℂ
noncomputable def mat (a b c d : ℂ) : A :=
  (a • fst ℂ ℂ ℂ + b • snd ℂ ℂ ℂ).prod (c • fst ℂ ℂ ℂ + d • snd ℂ ℂ ℂ)

lemma mat_apply (a b c d : ℂ) (x : X) :
    mat a b c d x = (a*x.1+b*x.2, c*x.1+d*x.2) := rfl

lemma continuous_mat {Y : Type*} [TopologicalSpace Y] {a b c d : Y → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t ↦ mat (a t) (b t) (c t) (d t))  := by
  change Continuous (fun t ↦ (prodₗᵢ (𝕜 := ℂ) ℂ) (a t • fst ℂ ℂ ℂ + b t • snd ℂ ℂ ℂ,
    c t • fst ℂ ℂ ℂ + d t • snd ℂ ℂ ℂ))
  apply (prodₗᵢ (𝕜 := ℂ) ℂ).continuous.comp
  fun_prop

noncomputable def diag : A := mat 1 0 0 (-1)

noncomputable def turn (z : ℂ) : Aˣ where
  val := mat (1-z^2) (2*z-z^3) (-z) (1-z^2)
  inv := mat (1-z^2) (z^3-2*z) z (1-z^2)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext <;> simp [ContinuousLinearMap.mul_apply, mat_apply] <;> ring
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext <;> simp [ContinuousLinearMap.mul_apply, mat_apply] <;> ring

lemma continuous_turn : Continuous turn := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_mat (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
    continuous_mat (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩

lemma turn_zero : turn 0 = 1 := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  simp [turn,mat_apply]

lemma quasi_of_bounds (u : Aˣ) (hu : ‖(u : A)‖ ≤ 1) (hv : ‖(↑(u⁻¹) : A)‖ ≤ 1) :
    u ∈ quasiUnitary := by
  have hb {v : Aˣ} (h1 : ‖(v : A)‖ ≤ 1) (h2 : ‖(↑(v⁻¹) : A)‖ ≤ 1) (x : A) :
      ‖(↑(v⁻¹) : A) * x * ↑v‖ ≤ ‖x‖ := by
    calc
      _ ≤ (‖(↑(v⁻¹) : A)‖ * ‖x‖) * ‖(v : A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * ‖x‖) * 1 := by gcongr
      _ = _ := by ring
  have he (x : A) : ‖(↑(u⁻¹) : A) * x * ↑u‖ = ‖x‖ := by
    apply (hb hu hv x).antisymm
    simpa [mul_assoc] using hb (v := u⁻¹) hv (by simpa) ((↑(u⁻¹) : A) * x * ↑u)
  apply Isometry.of_dist_eq
  intro x y
  simpa only [dist_eq_norm,mul_sub,sub_mul] using he (x-y)

lemma turn_one_quasi : turn 1 ∈ quasiUnitary := by
  apply quasi_of_bounds
  all_goals
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    norm_num [turn, mat_apply, Prod.norm_def, max_comm, show (1:ℂ)-2 = -1 by norm_num, show (2:ℂ)-1 = 1 by norm_num]

lemma diag_sq : diag * diag = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [diag, ContinuousLinearMap.mul_apply,mat_apply]

lemma norm_diag : ‖diag‖ ≤ 1 := by
  apply diag.opNorm_le_bound zero_le_one
  intro x
  simp [diag,mat_apply,Prod.norm_def]

noncomputable def conjDiag (u : Aˣ) : A := (↑(u⁻¹) : A) * diag * ↑u

lemma square_conj (u : Aˣ) : conjDiag u * conjDiag u = 1 := by
  simp [conjDiag,mul_assoc, ← mul_assoc diag diag,diag_sq]

noncomputable def phase (a : ℂ) : ℂ := (‖a‖ : ℂ)/a

lemma phase_bound (a : ℂ) : ‖phase a‖ ≤ 1 := by
  by_cases h : a = 0
  · simp [phase,h]
  · simp [phase,norm_div,Complex.norm_real, Real.norm_of_nonneg, norm_ne_zero_iff.mpr h]

lemma phase_mul (a : ℂ) : phase a * a = (‖a‖ : ℂ) := by
  by_cases h : a = 0 <;> simp [phase,h]

lemma first_row (T : A) (x y : ℂ) :
    (T (x,y)).1 = x * (T (1,0)).1 + y * (T (0,1)).1 := by
  have he : (x,y) = x • ((1,0) : X) + y • ((0,1) : X) := by ext <;> simp
  rw [he, map_add, map_smul, map_smul]
  rfl

lemma obstruction (u : Aˣ) (hu : u ∈ quasiUnitary) :
    ((conjDiag u (1,0)).1).re ≠ 1/2 := by
  let T := conjDiag u
  let a := (T (1,0)).1
  let b := (T (0,1)).1
  let c := (T (1,0)).2
  have hdist := hu.dist_eq diag 0
  have hT : ‖T‖ ≤ 1 := (by simpa [T,conjDiag,dist_eq_norm] using hdist : ‖T‖ = ‖diag‖).le.trans norm_diag
  have hball (v : X) (hv : ‖v‖ ≤ 1) : ‖T v‖ ≤ 1 := (T.unit_le_opNorm v hv).trans hT
  have hc : ‖c‖ ≤ 1 := (_root_.norm_snd_le _).trans (hball (1,0) (by simp [Prod.norm_def]))
  have hab : ‖a‖ + ‖b‖ ≤ 1 := by
    have h := (_root_.norm_fst_le _).trans (hball (phase a,phase b)
      (by simpa [Prod.norm_def] using And.intro (phase_bound a) (phase_bound b)))
    rw [first_row] at h
    change ‖phase a * a + phase b * b‖ ≤ 1 at h
    rw [phase_mul, phase_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    exact h
  have hsq : a*a+b*c = 1 := by
    have h := congrArg (fun V : A ↦ (V (1,0)).1) (square_conj u)
    change (T (T (1,0))).1 = 1 at h
    rw [← Prod.eta (T (1,0)),first_row] at h
    simpa [a,b,c,mul_comm] using h
  have hnum : 1 ≤ ‖a‖*‖a‖ + ‖b‖*‖c‖ := by
    simpa only [hsq,norm_one,norm_mul] using norm_add_le (a*a) (b*c)
  have hh := mul_le_mul_of_nonneg_left hc (norm_nonneg b)
  have ha : ‖a‖ = 0 ∨ ‖a‖ = 1 := by
    have h0 := norm_nonneg a
    have h1 := norm_nonneg b
    have hle : ‖a‖ ≤ 1 := by linarith
    rcases eq_or_lt_of_le h0 with he|h0
    · exact Or.inl he.symm
    right
    by_contra hn
    have hlt := lt_of_le_of_ne hle hn
    nlinarith [mul_pos h0 (sub_pos.mpr hlt)]
  change a.re ≠ 1/2
  rcases ha with ha|ha
  · have := norm_eq_zero.mp ha
    simp [this]
  · have hb : b = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    rw [hb,zero_mul,add_zero] at hsq
    have hz : (a-1)*(a+1)=0 := by linear_combination hsq
    rcases mul_eq_zero.mp hz with h|h
    · simp [sub_eq_zero.mp h]
    · have ha' : a = -1 := by linear_combination h
      norm_num [ha']

end QuasiUnitaryExample

open QuasiUnitaryExample

theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  rintro ⟨H, _, hQ, hfix⟩
  let p (t : unitInterval) := H (1,turn (t : ℝ))
  let f (t : unitInterval) := ((conjDiag (p t) (1,0)).1).re
  have hp : Continuous p := by
    unfold p
    apply H.continuous.comp
    exact continuous_const.prodMk (continuous_turn.comp (Complex.continuous_ofReal.comp continuous_subtype_val))
  have hf : Continuous f := by
    unfold f conjDiag
    fun_prop
  have hI : (1 : Aˣ) ∈ quasiUnitary := by
    change Isometry _
    intro x y
    simp
  have h0 : f 0 = 1 := by
    simp [f,p,turn_zero,hfix _ _ hI,conjDiag,diag,mat_apply]
  have h1 : f 1 = -1 := by
    change ((conjDiag (H (1,turn (1:ℂ))) (1,0)).1).re = -1
    rw [hfix _ _ turn_one_quasi]
    norm_num [conjDiag,turn,diag,mul_apply_eq_comp,mat_apply]
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hf
    (show (1/2 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [h0,h1]; constructor <;> norm_num)
  exact obstruction (p t) (hQ _) ht
