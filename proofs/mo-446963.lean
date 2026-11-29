import OMAStatements.S_mo_446963

open Polynomial OMA.S_mo_446963

theorem OMA.solution : type_of% @OMA.S_mo_446963.main := by
  intro m
  unfold cyclic
  congr 1
  ext U
  constructor
  · rintro ⟨h1,hm,hd⟩
    refine ⟨?_,hm,hd⟩
    induction m with
    | zero => simpa using h1
    | succ n ih => simpa only [pow_succ'] using hm _ ih
  · rintro ⟨hp,hm,hd⟩
    refine ⟨?_,hm,hd⟩
    induction m with
    | zero => simpa using hp
    | succ n ih =>
      apply ih
      have h := U.neg_mem (hd _ hp)
      rw [neg_neg,derivative_X_pow_succ,← smul_eq_C_mul] at h
      have hh := U.smul_mem ((n:ℂ)+1)⁻¹ h
      simpa only [smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:ℂ)+1≠0),one_smul] using hh
