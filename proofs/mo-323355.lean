import OMAStatements.S_mo_323355

/-!
Disproof for mo-323355, with d = 2 and K = 6. Let u = (pi, pi). For an integer vector k with
|k|^2 = n, the sum of its entries has the parity of n, so every eigenfunction with eigenvalue -n
satisfies f(x + u) = (-1)^n f(x). Take the points t, t + u, s, s + u and two more, with signs
+, +, +, -, -, -. The first pair forces n even and the second pair forces n odd.
-/

open OMA.S_mo_323355

theorem OMA.mo323355_cos (s : ℤ) (y : Real.Angle) :
    Real.Angle.cos (y + s • (Real.pi : Real.Angle)) =
      (if Even s then 1 else -1) * Real.Angle.cos y := by
  rcases Int.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rw [mul_comm, mul_zsmul, Real.Angle.two_zsmul_coe_pi, zsmul_zero, add_zero]
    simp
  · rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, Real.Angle.two_zsmul_coe_pi, zsmul_zero,
      zero_add, Real.Angle.cos_antiperiodic y]
    simp

theorem OMA.mo323355_sin (s : ℤ) (y : Real.Angle) :
    Real.Angle.sin (y + s • (Real.pi : Real.Angle)) =
      (if Even s then 1 else -1) * Real.Angle.sin y := by
  rcases Int.even_or_odd' s with ⟨m, rfl | rfl⟩
  · rw [mul_comm, mul_zsmul, Real.Angle.two_zsmul_coe_pi, zsmul_zero, add_zero]
    simp
  · rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, Real.Angle.two_zsmul_coe_pi, zsmul_zero,
      zero_add, Real.Angle.sin_antiperiodic y]
    simp

theorem OMA.mo323355_parity {d : ℕ} (k : Fin d → ℤ) (n : ℕ) (h : ∑ l, (k l) ^ 2 = (n : ℤ)) :
    (Even (∑ l, k l) ↔ Even n) := by
  have h1 : Even (∑ l, ((k l) ^ 2 - k l)) := by
    refine Finset.even_sum _ fun l _ => ?_
    have := Int.even_mul_pred_self (k l)
    rwa [show k l * (k l - 1) = (k l) ^ 2 - k l by ring] at this
  rw [Finset.sum_sub_distrib, h, Int.even_sub] at h1
  rw [← h1, Int.even_coe_nat]

theorem OMA.mo323355_shift {d : ℕ} (f : (Fin d → Real.Angle) → ℝ) (n : ℕ)
    (S : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℝ) (hS : ∀ k ∈ S, ∑ l, (k l) ^ 2 = (n : ℤ))
    (hf : ∀ x : Fin d → Real.Angle, f x = ∑ k ∈ S, (a k * Real.Angle.cos (∑ l, k l • x l) +
      b k * Real.Angle.sin (∑ l, k l • x l)))
    (x : Fin d → Real.Angle) :
    f (x + fun _ => (Real.pi : Real.Angle)) = (if Even n then 1 else -1) * f x := by
  rw [hf, hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsum : ∑ l, k l • (x + (fun _ => (Real.pi : Real.Angle)) : Fin d → Real.Angle) l =
      ∑ l, k l • x l + (∑ l, k l) • (Real.pi : Real.Angle) := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
  rw [hsum, OMA.mo323355_cos, OMA.mo323355_sin]
  simp only [OMA.mo323355_parity k n (hS k hk)]
  ring

theorem OMA.mo323355_pos {r : ℝ} (h : Real.sign r = 1) : 0 < r := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [Real.sign_of_neg hr] at h
    norm_num at h
  · rw [hr, Real.sign_zero] at h
    norm_num at h
  · exact hr

theorem OMA.mo323355_neg {r : ℝ} (h : Real.sign r = -1) : r < 0 := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · exact hr
  · rw [hr, Real.sign_zero] at h
    norm_num at h
  · rw [Real.sign_of_pos hr] at h
    norm_num at h

noncomputable def OMA.mo323355_c : Fin 6 → ℝ := ![0, 1, 1 / 2, 3 / 2, 1 / 4, 5 / 4]

theorem OMA.mo323355_c_inj (i j : Fin 6) (k : ℤ)
    (h : OMA.mo323355_c i - OMA.mo323355_c j = 2 * k) : i = j := by
  have hb : ∀ i, 0 ≤ OMA.mo323355_c i ∧ OMA.mo323355_c i < 2 := by
    intro i
    fin_cases i <;> simp [OMA.mo323355_c] <;> norm_num
  have hk : k = 0 := by
    have h1 : (-1 : ℝ) < k := by linarith [(hb i).1, (hb j).2]
    have h2 : (k : ℝ) < 1 := by linarith [(hb i).2, (hb j).1]
    have h3 : -1 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  rw [hk, Int.cast_zero, mul_zero, sub_eq_zero] at h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [OMA.mo323355_c] at h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323355.main) := by
  intro h
  obtain ⟨f, ⟨-, n, S, a, b, hS, hf⟩, hsign⟩ := h 2 le_rfl 6 (by norm_num)
    (fun i _ => ((OMA.mo323355_c i * Real.pi : ℝ) : Real.Angle)) ![1, 1, 1, -1, -1, -1]
    (by
      intro i j hij
      have h0 := congrFun hij 0
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h0
      refine OMA.mo323355_c_inj i j k ?_
      have hpi := Real.pi_pos
      have : (OMA.mo323355_c i - OMA.mo323355_c j) * Real.pi = (2 * k) * Real.pi := by
        linarith
      exact mul_right_cancel₀ hpi.ne' this)
    (by intro i; fin_cases i <;> simp)
    (by simp [Fin.sum_univ_succ])
  have hshift := OMA.mo323355_shift f n S a b hS hf
  have e1 : (fun _ : Fin 2 => ((OMA.mo323355_c 1 * Real.pi : ℝ) : Real.Angle)) =
      (fun _ : Fin 2 => ((OMA.mo323355_c 0 * Real.pi : ℝ) : Real.Angle)) +
        fun _ => (Real.pi : Real.Angle) := by
    funext l
    simp [OMA.mo323355_c]
  have e3 : (fun _ : Fin 2 => ((OMA.mo323355_c 3 * Real.pi : ℝ) : Real.Angle)) =
      (fun _ : Fin 2 => ((OMA.mo323355_c 2 * Real.pi : ℝ) : Real.Angle)) +
        fun _ => (Real.pi : Real.Angle) := by
    funext l
    simp only [Pi.add_apply, ← Real.Angle.coe_add]
    congr 1
    simp [OMA.mo323355_c]
    ring
  have s0 : 0 < f (fun _ => ((OMA.mo323355_c 0 * Real.pi : ℝ) : Real.Angle)) :=
    OMA.mo323355_pos (by simpa using hsign 0)
  have s1 : 0 < f (fun _ => ((OMA.mo323355_c 1 * Real.pi : ℝ) : Real.Angle)) :=
    OMA.mo323355_pos (by simpa using hsign 1)
  have s2 : 0 < f (fun _ => ((OMA.mo323355_c 2 * Real.pi : ℝ) : Real.Angle)) :=
    OMA.mo323355_pos (by simpa using hsign 2)
  have s3 : f (fun _ => ((OMA.mo323355_c 3 * Real.pi : ℝ) : Real.Angle)) < 0 :=
    OMA.mo323355_neg (by simpa using hsign 3)
  rw [e1, hshift] at s1
  rw [e3, hshift] at s3
  by_cases hn : Even n
  · simp only [hn, if_true, one_mul] at s3
    linarith
  · simp only [hn, if_false] at s1
    linarith
