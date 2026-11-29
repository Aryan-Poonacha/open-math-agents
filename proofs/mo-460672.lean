import OMAStatements.S_mo_460672

open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm
  CongruenceSubgroup MatrixGroups

private theorem vanishes : E₆ UpperHalfPlane.I = 0 := by
  letI : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 := by
    rw [Gamma_one_coe_eq_SL]
    infer_instance
  have h := slash_action_eqn_SL'' E₆ (mem_Gamma_one S) UpperHalfPlane.I
  have hfix : S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [modular_S_smul]
    apply UpperHalfPlane.ext
    change (-Complex.I)⁻¹ = Complex.I
    simp [Complex.inv_I]
  have hp : Complex.I ^ (6 : ℤ) = -1 := by
    change Complex.I ^ (6 : ℕ) = -1
    exact (Complex.I_pow_eq_pow_mod 6).trans Complex.I_sq
  rw [hfix, denom_S, UpperHalfPlane.coe_I, hp, neg_one_mul] at h
  linear_combination (1/2 : ℂ) * h

theorem OMA.solution : type_of% @OMA.S_mo_460672.main := by
  refine ⟨EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 6) ⟨3,rfl⟩, ?_⟩
  rintro ⟨N,r,c,hN,hc,h⟩
  have hn : ∀ d ∈ N.divisors, (eta ((d : ℂ) * (UpperHalfPlane.I : ℂ))) ^ r d ≠ 0 := by
    intro d hd
    apply zpow_ne_zero
    apply eta_ne_zero
    change 0 < ((d : ℂ) * Complex.I).im
    simpa using (show (0:ℝ) < d by exact_mod_cast Nat.pos_of_mem_divisors hd)
  exact (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr hn)) ((h UpperHalfPlane.I).symm.trans vanishes)
