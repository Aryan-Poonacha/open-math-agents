import OMAStatements.S_mo_159681

open MvPolynomial

/-- The exponent vector of `x^4`. -/
noncomputable def mo159681_d1 : Fin 3 →₀ ℕ := Finsupp.single 0 4

/-- The exponent vector of `y^3 z`. -/
noncomputable def mo159681_d2 : Fin 3 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 2 1

/-- The form `x^4 + y^3 z`. -/
noncomputable def mo159681_f : MvPolynomial (Fin 3) ℤ :=
  monomial mo159681_d1 1 + monomial mo159681_d2 1

theorem mo159681_ne : mo159681_d1 ≠ mo159681_d2 := by
  intro h
  have h0 := congrArg (fun d : Fin 3 →₀ ℕ => d 0) h
  simp [mo159681_d1, mo159681_d2] at h0

theorem mo159681_coeff (d : Fin 3 →₀ ℕ) :
    mo159681_f.coeff d = (if mo159681_d1 = d then 1 else 0) + (if mo159681_d2 = d then 1 else 0) := by
  simp [mo159681_f, coeff_monomial]

theorem mo159681_support (d : Fin 3 →₀ ℕ) (hd : d ∈ mo159681_f.support) :
    d = mo159681_d1 ∨ d = mo159681_d2 := by
  rw [mem_support_iff, mo159681_coeff] at hd
  by_cases h1 : mo159681_d1 = d
  · exact Or.inl h1.symm
  · by_cases h2 : mo159681_d2 = d
    · exact Or.inr h2.symm
    · simp [h1, h2] at hd

theorem mo159681_mem1 : mo159681_d1 ∈ mo159681_f.support := by
  rw [mem_support_iff, mo159681_coeff]
  simp [mo159681_ne.symm]

theorem mo159681_mem2 : mo159681_d2 ∈ mo159681_f.support := by
  rw [mem_support_iff, mo159681_coeff]
  simp [mo159681_ne]

theorem mo159681_disj : Disjoint mo159681_d1.support mo159681_d2.support := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [Finsupp.mem_support_iff] at hi1 hi2
  fin_cases i <;> simp [mo159681_d1, mo159681_d2] at hi1 hi2

theorem mo159681_irreducible : Irreducible mo159681_f := by
  refine irreducible_of_disjoint_support (d := mo159681_d2) (i := 2)
    ⟨mo159681_d1, mo159681_mem1, mo159681_d2, mo159681_mem2, mo159681_ne⟩ mo159681_mem2
    (by simp [mo159681_d2]) ?_ ?_
  · intro a ha b hb hab
    rcases mo159681_support a ha with rfl | rfl <;> rcases mo159681_support b hb with rfl | rfl
    · exact absurd rfl hab
    · exact mo159681_disj
    · exact mo159681_disj.symm
    · exact absurd rfl hab
  · intro r hr
    have h := hr mo159681_d1
    rw [mo159681_coeff] at h
    simp [mo159681_ne.symm] at h
    exact isUnit_of_dvd_one h

theorem mo159681_homogeneous : mo159681_f.IsHomogeneous 4 := by
  refine IsHomogeneous.add (isHomogeneous_monomial _ ?_) (isHomogeneous_monomial _ ?_)
  · simp [mo159681_d1]
  · simp [mo159681_d2]

theorem mo159681_eval (v : Fin 3 → ℤ) : eval v mo159681_f = v 0 ^ 4 + v 1 ^ 3 * v 2 := by
  simp [mo159681_f, mo159681_d1, mo159681_d2, eval_monomial, Finsupp.prod_add_index', pow_add]

theorem mo159681_count (p : ℕ) (hp : 0 < p) :
    p ^ 7 ≤ OMA.S_mo_159681.rho mo159681_f (p ^ 3) := by
  have hlt : ∀ i : Fin (p ^ 2), p * i.val < p ^ 3 := by
    intro i
    have h1 : p * i.val < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left i.isLt hp
    have h2 : p * p ^ 2 = p ^ 3 := by ring
    omega
  have hdiv : ∀ a : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3),
      ((p ^ 3 : ℕ) : ℤ) ∣ eval (fun i => (((![(⟨p * a.1.val, hlt a.1⟩ : Fin (p ^ 3)),
        ⟨p * a.2.1.val, hlt a.2.1⟩, a.2.2] : Fin 3 → Fin (p ^ 3)) i).val : ℤ)) mo159681_f := by
    intro a
    rw [mo159681_eval]
    refine ⟨(p : ℤ) * (a.1.val : ℤ) ^ 4 + (a.2.1.val : ℤ) ^ 3 * (a.2.2.val : ℤ), ?_⟩
    simp
    ring
  have hinj : Function.Injective (fun a : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3) =>
      (⟨![(⟨p * a.1.val, hlt a.1⟩ : Fin (p ^ 3)), ⟨p * a.2.1.val, hlt a.2.1⟩, a.2.2], hdiv a⟩ :
        {v : Fin 3 → Fin (p ^ 3) //
          ((p ^ 3 : ℕ) : ℤ) ∣ eval (fun i => ((v i).val : ℤ)) mo159681_f})) := by
    intro a b hab
    have h := congrArg Subtype.val hab
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.mk.injEq,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have e0 : a.1 = b.1 := Fin.ext (Nat.eq_of_mul_eq_mul_left hp h0)
    have e1 : a.2.1 = b.2.1 := Fin.ext (Nat.eq_of_mul_eq_mul_left hp h1)
    exact Prod.ext e0 (Prod.ext e1 h2)
  have hcard := Nat.card_le_card_of_injective _ hinj
  have hc : Nat.card (Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3)) = p ^ 7 := by
    simp [Nat.card_eq_fintype_card]
    ring
  rw [hc] at hcard
  exact hcard

theorem OMA.solution : type_of% @OMA.S_mo_159681.main := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h mo159681_f 4 mo159681_irreducible mo159681_homogeneous (by norm_num)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (⌈C⌉₊ + 1)
  have h1 := hbound p 3 hp le_rfl
  have h2 := mo159681_count p hp.pos
  have h3 : ((p ^ 7 : ℕ) : ℝ) ≤ (OMA.S_mo_159681.rho mo159681_f (p ^ 3) : ℝ) := by
    exact_mod_cast h2
  have hpC : C < (p : ℝ) := by
    have h4 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have h5 : ((⌈C⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpge
    push_cast at h5
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h6 : (p : ℝ) ^ 7 ≤ C * (p : ℝ) ^ 6 := by
    have h7 : (3 * 3 - 3 : ℕ) = 6 := by norm_num
    rw [h7] at h1
    push_cast at h3
    linarith
  have h8 : (p : ℝ) ^ 7 = (p : ℝ) * (p : ℝ) ^ 6 := by ring
  rw [h8] at h6
  have h9 := le_of_mul_le_mul_right h6 (by positivity : (0 : ℝ) < (p : ℝ) ^ 6)
  linarith
