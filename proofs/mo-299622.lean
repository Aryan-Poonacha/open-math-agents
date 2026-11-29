import OMAStatements.S_mo_299622
open TopologicalSpace MeasureTheory
open scoped InnerProductSpace
namespace GraphExample

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def e (n : ℕ) : H := lp.single 2 n 1

theorem dense_basis : Dense (Submodule.span ℂ (Set.range e) : Set H) := by
  let b : HilbertBasis ℕ ℂ H := ⟨LinearIsometryEquiv.refl ℂ H⟩
  have hb : (fun i => b i) = e := by
    funext i
    rw [← b.repr_symm_single i]; rfl
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← hb]
  exact b.dense_span

theorem sep : SeparableSpace H := by
  have hb := (Set.countable_range e).isSeparable.span (R := ℂ) |>.closure
  rw [dense_basis.closure_eq] at hb
  exact isSeparable_univ_iff.mp hb

noncomputable def shiftSeq (x : H) : ℕ → ℂ
  | 0 => 0
  | n+1 => x n

theorem shift_mem (x : H) : Memℓp (shiftSeq x) 2 := by
  apply memℓp_gen
  rw [← summable_nat_add_iff 1]
  exact x.2.summable (by norm_num)

noncomputable def shiftLin : H →ₗ[ℂ] H where
  toFun x := ⟨shiftSeq x, shift_mem x⟩
  map_add' x y := by
    ext n
    change shiftSeq (x+y) n = shiftSeq x n + shiftSeq y n
    cases n <;> simp [shiftSeq]
  map_smul' c x := by ext n; cases n <;> simp [shiftSeq]

theorem shift_norm (x : H) : ‖shiftLin x‖ = ‖x‖ := by
  have hp : 0 < (2:ENNReal).toReal := by norm_num
  have he := ((shift_mem x).summable hp).tsum_eq_zero_add
  have ha := lp.norm_rpow_eq_tsum hp (shiftLin x)
  have hb := lp.norm_rpow_eq_tsum hp x
  change _ = ∑' i, ‖shiftSeq x i‖ ^ (2:ENNReal).toReal at ha
  rw [he] at ha
  simp only [shiftSeq, norm_zero, ENNReal.toReal_ofNat, Real.rpow_ofNat] at ha hb
  nlinarith [norm_nonneg (shiftLin x), norm_nonneg x]

noncomputable def shift : H →L[ℂ] H :=
  shiftLin.mkContinuous 1 fun x => by simp [shift_norm]

theorem shift_bound : ‖shift‖ ≤ 1 := shift.opNorm_le_bound zero_le_one fun x => by
  change ‖shiftLin x‖ ≤ _; simp [shift_norm]

noncomputable def weight (n : ℕ) : ℝ := (1/4)^n

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_le (n : ℕ) : weight n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem diag_le (x : H) (i : ℕ) : ‖(weight i : ℂ)*x i‖ ≤ ‖x i‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _).le]
  simpa using mul_le_mul_of_nonneg_right (weight_le i) (norm_nonneg _)

noncomputable def diag : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => (weight n : ℂ)*x n, x.2.mono' (diag_le x)⟩
  map_add' x y := by ext n; change _ * (x n + y n) = _; exact mul_add _ _ _
  map_smul' c x := by ext n; change _ * (c * x n) = c * (_ * x n); ring

theorem diag_apply (x : H) (n : ℕ) : diag x n = (weight n : ℂ)*x n := rfl

theorem diag_inj : Function.Injective diag := by
  intro x y h
  ext n
  have he := congrArg (fun t : H => t n) h
  change (weight n : ℂ)*x n = (weight n : ℂ)*y n at he
  exact mul_left_cancel₀ (by exact_mod_cast (weight_pos n).ne') he

theorem diag_symm (x y : H) : ⟪diag x,y⟫_ℂ = ⟪x,diag y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp [diag_apply, RCLike.inner_apply, mul_left_comm, mul_assoc]

theorem diag_e (n : ℕ) : diag (e n) = (weight n : ℂ) • e n := by
  ext i
  change (weight i : ℂ) * e n i = (weight n : ℂ) * e n i
  by_cases h : i = n
  · subst i; rfl
  · simp [e, lp.single_apply, h]

theorem range_dense : Dense (LinearMap.range diag : Set H) := by
  apply dense_basis.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  refine ⟨(weight n : ℂ)⁻¹ • e n, ?_⟩
  rw [map_smul, diag_e, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (weight_pos n).ne'), one_smul]

noncomputable def eqv : H ≃ₗ[ℂ] LinearMap.range diag := LinearEquiv.ofInjective diag diag_inj

theorem eqv_val (x : H) : (eqv x : H) = diag x := rfl

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

theorem graph_adjoint (y z : H) :
    (∀ x : LinearMap.range diag, ⟪eqv.symm x,y⟫_ℂ = ⟪(x:H),z⟫_ℂ) ↔
      ∃ v : LinearMap.range diag, (v:H)=y ∧ eqv.symm v=z := by
  constructor
  · intro h
    refine ⟨eqv z, ?_, eqv.symm_apply_apply z⟩
    rw [eqv_val]
    apply ext_inner_left ℂ
    intro w
    simpa only [eqv.symm_apply_apply, eqv_val, diag_symm] using (h (eqv w)).symm
  · rintro ⟨v,rfl,rfl⟩ x
    obtain ⟨w,rfl⟩ := eqv.surjective x
    obtain ⟨u,rfl⟩ := eqv.surjective v
    simp only [eqv.symm_apply_apply, eqv_val, diag_symm]

theorem unbounded :
    ¬ ∃ c : ℝ, ∀ x : LinearMap.range diag, ‖eqv.symm x‖ ≤ c * ‖(x:H)‖ := by
  rintro ⟨c,hc⟩
  have hall (n : ℕ) : 1 ≤ c*weight n := by
    simpa only [eqv.symm_apply_apply, eqv_val, diag_e, norm_smul, norm_e, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (weight_pos n).le] using hc (eqv (e n))
  have h0 := hall 0
  simp [weight] at h0
  have hc0 : 0 < c := by linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc0) (by norm_num : (1/4:ℝ) < 1)
  have hh := (lt_div_iff₀ hc0).mp hn
  change weight n * c < 1 at hh
  nlinarith [hall n]

noncomputable def T : H →L[ℂ] H := 1 - (1/2:ℂ) • shift
noncomputable def R : H →L[ℂ] H := 1 - (2:ℂ) • shift

theorem bij : Function.Bijective T := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mp
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  norm_num
  linarith [shift_bound]

theorem intertwine (x : H) : T (diag x) = diag (R x) := by
  ext n
  change (weight n:ℂ)*x n - (1/2:ℂ)*shiftSeq (diag x) n =
    (weight n:ℂ)*(x n - 2*shiftSeq x n)
  cases n with
  | zero => simp [shiftSeq]
  | succ n =>
    simp only [shiftSeq, diag_apply, weight, pow_succ, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

noncomputable def restricted : LinearMap.range diag →ₗ[ℂ] LinearMap.range diag :=
  eqv.toLinearMap.comp (R.toLinearMap.comp eqv.symm.toLinearMap)

theorem rest_eq (x : H) : restricted (eqv x) = eqv (R x) := by simp [restricted]

theorem respects (v : LinearMap.range diag) : (restricted v : H) = T (v:H) := by
  obtain ⟨x,rfl⟩ := eqv.surjective v
  rw [rest_eq, eqv_val, eqv_val, intertwine]

theorem graph_bound : ∃ c : ℝ, ∀ v : LinearMap.range diag,
    ‖(restricted v:H)‖ + ‖eqv.symm (restricted v)‖ ≤ c*(‖(v:H)‖ + ‖eqv.symm v‖) := by
  refine ⟨max ‖T‖ ‖R‖, ?_⟩
  intro v
  obtain ⟨x,rfl⟩ := eqv.surjective v
  rw [respects, rest_eq, eqv.symm_apply_apply, eqv.symm_apply_apply, mul_add]
  exact add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))

theorem gap (x : H) : (1/2 : ℝ) ≤ ‖R x - e 0‖ := by
  let u := (2:ℂ) • shift x + e 0
  have horth : ⟪(2:ℂ) • shift x,e 0⟫_ℂ = 0 := by
    rw [inner_smul_left, e, lp.inner_single_right]
    change _ * ⟪(0:ℂ), (1:ℂ)⟫_ℂ = 0
    simp
  have hn : ‖shift x‖ = ‖x‖ := shift_norm x
  have hnorm : ‖u‖^2 = (2*‖x‖)^2+1 := by
    dsimp only [u]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_e]
    rw [hn]
    norm_num; ring
  have h1 : 1 ≤ ‖u‖ := by nlinarith [sq_nonneg (2*‖x‖), norm_nonneg u]
  have h2 : 2*‖x‖ ≤ ‖u‖ := by nlinarith [norm_nonneg u, norm_nonneg x]
  have hd : R x - e 0 = x-u := by
    change (x - (2:ℂ) • shift x) - e 0 = x - ((2:ℂ) • shift x + e 0)
    abel
  rw [hd]
  have ht := norm_sub_le_norm_sub_add_norm_sub u x 0
  rw [sub_zero, sub_zero, norm_sub_rev u x] at ht
  linarith

end GraphExample

open GraphExample

theorem OMA.solution : type_of% @OMA.S_mo_299622.main := by
  intro h
  let : SeparableSpace H := sep
  obtain ⟨v,hv⟩ := h H (LinearMap.range diag) eqv.symm.toLinearMap range_dense graph_adjoint
    unbounded T restricted bij respects graph_bound (eqv (e 0)) (1/2) (by norm_num)
  obtain ⟨x,rfl⟩ := eqv.surjective v
  simp only [rest_eq, LinearEquiv.coe_coe, eqv.symm_apply_apply] at hv
  linarith [gap x, norm_nonneg ((eqv (R x):H) - (eqv (e 0):H))]
