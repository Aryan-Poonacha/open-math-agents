import OMAStatements.S_mo_293742

open OMA.S_mo_293742

theorem OMA.solution : type_of% @OMA.S_mo_293742.main := by
  intro h
  have hh := h 3 1 (by decide)
  have hr : rho 3 = 1 := by
    have hv : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    norm_num [rho, hv]
  dsimp only at hh
  rw [hr] at hh
  let S := {x : Fin 3 → ℝ // form 1 x x = 1}
  let v : C(S, Fin 3 → ℝ) := ⟨fun p => ![0, -p.1 2, p.1 1], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).neg
    · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val⟩
  apply hh
  refine ⟨fun _ => v, ?_, ?_⟩
  · intro p i
    change form 1 p.1 ![0, -p.1 2, p.1 1] = 0
    simp [form, Fin.sum_univ_three]
    ring
  · intro p
    rw [linearIndependent_unique_iff]
    intro hz
    have h1 := congrFun hz 1
    have h2 := congrFun hz 2
    change -p.1 2 = 0 at h1
    change p.1 1 = 0 at h2
    have hp := p.property
    simp [form, Fin.sum_univ_three, h2, neg_eq_zero.mp h1] at hp
    nlinarith [sq_nonneg (p.1 0)]
