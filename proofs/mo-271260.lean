import OMAStatements.S_mo_271260

open OMA.S_mo_271260

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro claimed
  let G := Equiv.Perm (Fin 3)
  letI : MulAction G G := Monoid.toMulAction G
  have regular : ∀ x x' : G, ∃! g : G, g • x = x' := by
    intro x x'
    refine ⟨x' * x⁻¹, ?_, ?_⟩
    · change (x' * x⁻¹) * x = x'
      rw [mul_assoc, inv_mul_cancel, mul_one]
    · intro g hg
      change g * x = x' at hg
      have cancelled := congrArg (fun z => z * x⁻¹) hg
      rw [mul_assoc, mul_inv_cancel, mul_one] at cancelled
      exact cancelled
  have consequence := claimed G G G regular regular
  dsimp only at consequence
  rcases consequence with ⟨action, acts, torsor⟩
  letI := action
  let a : G := Equiv.swap 0 1
  let b : G := Equiv.swap 1 2
  let r := balancingStep G G G
  let p : Quot r := Quot.mk r (1, 1)
  let q : Quot r := Quot.mk r (a * b, 1)
  have balanced : Quot.mk r (a * b, 1) = Quot.mk r (b * a, 1) := by
    calc
      Quot.mk r (a * b, 1) = Quot.mk r (b, a) := by
        apply Quot.sound
        exact ⟨a, b, 1, by simp [smul_eq_mul], by simp [smul_eq_mul]⟩
      _ = Quot.mk r (1, b * a) := by
        apply Quot.sound
        exact ⟨b, 1, a, by simp [smul_eq_mul], by simp [smul_eq_mul]⟩
      _ = Quot.mk r (b * a, 1) := by
        symm
        apply Quot.sound
        exact ⟨b * a, 1, 1, by simp [smul_eq_mul], by simp [smul_eq_mul]⟩
  obtain ⟨g, hg, unique⟩ := torsor p q
  have hab : (a * b) • p = q := by
    simpa [p, q, smul_eq_mul] using acts (a * b) 1 1
  have hba : (b * a) • p = q := by
    rw [acts]
    exact balanced.symm
  have commutes : a * b = b * a := (unique (a * b) hab).trans (unique (b * a) hba).symm
  have atZero := congrArg (fun e : G => e 0) commutes
  change (1 : Fin 3) = 2 at atZero
  omega
