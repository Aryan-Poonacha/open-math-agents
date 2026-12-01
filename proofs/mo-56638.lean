import OMAStatements.S_mo_56638
open Complex Finsupp
open scoped InnerProductSpace ComplexConjugate

namespace OMA.S_mo_56638
noncomputable section

private abbrev H := lp (fun _ : ℕ => ℂ) 2
private abbrev V := ℂ →₀ ℂ
private def weight (n : ℕ) : ℝ := Real.sqrt n.factorial
private theorem weight_pos (n : ℕ) : 0 < weight n := by
  dsimp [weight]; positivity
private theorem weight_sq (n : ℕ) : weight n ^ 2 = n.factorial := Real.sq_sqrt (by positivity)
private theorem weight_sqC (n : ℕ) : (weight n : ℂ)^2 = n.factorial := by exact_mod_cast weight_sq n

private def coherent (z : ℂ) : H := ⟨fun n => z^n / (weight n : ℂ), by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  convert! (Real.summable_pow_div_factorial (‖z‖^2)) using 1
  funext n
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n),
    div_pow,weight_sq,← pow_mul,← pow_mul,mul_comm n 2]⟩

private theorem coherent_inner (z w : ℂ) :
    ⟪coherent z,coherent w⟫_ℂ = Complex.exp (conj z*w) := by
  rw [lp.inner_eq_tsum,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro n
  change ⟪z^n / (weight n : ℂ), w^n / (weight n : ℂ)⟫_ℂ = _
  rw [RCLike.inner_apply',map_div₀,map_pow,Complex.conj_ofReal,mul_pow,div_mul_div_comm,
    ← sq,weight_sqC]

private theorem independent : LinearIndependent ℂ coherent := by
  let eval : H →ₗ[ℂ] (Multiplicative ℕ → ℂ) := LinearMap.pi fun n =>
    (weight n.toAdd : ℂ) • lp.evalₗ (fun _ : ℕ => ℂ) 2 n.toAdd
  apply LinearIndependent.of_comp eval
  convert! (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective using 1
  funext z n
  change (weight n.toAdd : ℂ)*(z^n.toAdd / (weight n.toAdd : ℂ)) = z^n.toAdd
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos _).ne')

private def embedC : V →ₗ[ℂ] H := Finsupp.linearCombination ℂ coherent
private noncomputable local instance : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V H embedC independent
private noncomputable local instance : InnerProductSpace ℂ V :=
  InnerProductSpace.induced embedC

private abbrev basisV (z : ℂ) : V := Finsupp.single z 1

private theorem basis_inner (z w : ℂ) : ⟪basisV z,basisV w⟫_ℂ = Complex.exp (conj z*w) := by
  change ⟪embedC (basisV z),embedC (basisV w)⟫_ℂ = _
  simpa [embedC,basisV] using coherent_inner z w

private def shiftV (a : ℂ) : V →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (fun z => Complex.exp (conj a*z) • basisV (z+a))

private theorem shift_basis (a z : ℂ) :
    shiftV a (basisV z) = Complex.exp (conj a*z) • basisV (z+a) := by
  simp [shiftV,basisV]

private theorem shift_symmetric (a : ℂ) : (shiftV a).IsSymmetric := by
  intro x y
  have basic (z w : ℂ) : ⟪shiftV a (basisV z),basisV w⟫_ℂ =
      ⟪basisV z,shiftV a (basisV w)⟫_ℂ := by
    simp only [shift_basis,inner_smul_left,inner_smul_right,basis_inner,← Complex.exp_conj,
      map_mul,starRingEnd_self_apply,map_add,← Complex.exp_add]
    congr 1
    ring
  have hs (z c : ℂ) : Finsupp.single z c = c • basisV z := by simp [basisV]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [inner_add_left,hx,hx']
  | single z c =>
    rw [hs,map_smul,inner_smul_left,inner_smul_left]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [inner_add_right,hy,hy']
    | single w c' =>
      rw [hs,map_smul,inner_smul_right,inner_smul_right,basic]

private theorem shift_comp (a b : ℂ) :
    (shiftV a).comp (shiftV b) = Complex.exp (conj a*b) • shiftV (a+b) := by
  apply (Finsupp.basisSingleOne (R := ℂ) (ι := ℂ)).ext
  intro z
  change shiftV a (shiftV b (basisV z)) = Complex.exp (conj a*b) • shiftV (a+b) (basisV z)
  simp only [shift_basis,map_smul,smul_smul,← Complex.exp_add,map_add]
  congr 2 <;> ring

private theorem shift_positive (a : ℂ) (x : V) :
    ∃ r : ℝ, 0 ≤ r ∧ ⟪shiftV a x,x⟫_ℂ = (r : ℂ) := by
  let b := a/2
  have hdouble : b+b = a := by dsimp [b]; ring
  have hcoef : Complex.exp (conj b*b) = (Real.exp (Complex.normSq b) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_exp]
  have hsq := LinearMap.congr_fun (shift_comp b b) x
  change shiftV b (shiftV b x) = Complex.exp (conj b*b) • shiftV (b+b) x at hsq
  rw [hdouble,hcoef] at hsq
  have hh := congrArg (fun z : V => ⟪z,x⟫_ℂ) hsq
  change ⟪shiftV b (shiftV b x),x⟫_ℂ = ⟪(Real.exp (Complex.normSq b) : ℂ) • shiftV a x,x⟫_ℂ at hh
  rw [shift_symmetric b,inner_self_eq_norm_sq_to_K,inner_smul_left,Complex.conj_ofReal] at hh
  refine ⟨‖shiftV b x‖^2 / Real.exp (Complex.normSq b),by positivity,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_pow]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')).mpr
  linear_combination -hh

end
end OMA.S_mo_56638

open OMA.S_mo_56638 in
theorem OMA.solution : type_of% @OMA.S_mo_56638.main := by
  let : NormedAddCommGroup V := NormedAddCommGroup.induced V H embedC independent
  let : InnerProductSpace ℂ V := InnerProductSpace.induced embedC
  refine ⟨V,inferInstance,inferInstance,?_,shiftV 1,shiftV (Real.pi*Complex.I),shift_positive 1,
    shift_positive _,?_,?_⟩
  · change ¬ Module.Finite ℂ (ℂ →₀ ℂ)
    simp
    exact ⟨not_subsingleton ℂ,inferInstance⟩
  · intro x
    have e1 := LinearMap.congr_fun (shift_comp 1 (Real.pi*Complex.I)) x
    have e2 := LinearMap.congr_fun (shift_comp (Real.pi*Complex.I) 1) x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_one,one_mul,mul_one,
      map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.exp_neg,Complex.exp_pi_mul_I,
      inv_neg,inv_one] at e1 e2
    rw [e1,e2,add_comm]
  · refine ⟨basisV 0,-1,by norm_num,?_⟩
    simp [shift_basis,inner_smul_left,basis_inner,Complex.exp_pi_mul_I]
