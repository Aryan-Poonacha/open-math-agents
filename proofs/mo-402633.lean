import OMAStatements.S_mo_402633

open MvPolynomial OMA.S_mo_402633

namespace OMA.S_mo_402633.Proof

def c : Fin 3 → ℕ := ![2,17,34]

-- Each binary block forces a square root whenever that block is nonzero.
noncomputable def quad (i : Fin 3) : MvPolynomial (Fin 3 × Bool) ℚ :=
  X (i,true) ^ 2 - C (c i : ℚ) * X (i,false) ^ 2

theorem quad_hom (i : Fin 3) : (quad i).IsHomogeneous 2 :=
  (isHomogeneous_X_pow _ _).sub (isHomogeneous_C_mul_X_pow _ _ _)

theorem quad_eval {K : Type} [Field K] [Algebra ℚ K] (x : Fin 3 × Bool → K) (i : Fin 3) :
    aeval x (quad i) = x (i,true) ^ 2 - (c i : K) * x (i,false) ^ 2 := by
  simp [quad]

theorem has_point {K : Type} [Field K] [Algebra ℚ K] (i : Fin 3) (s : K) (hs : s ^ 2 = c i) :
    Solvable quad K := by
  let x : Fin 3 × Bool → K := fun j ↦ if j.1 = i then (if j.2 then s else 1) else 0
  refine ⟨x, fun he ↦ ?_, fun j ↦ ?_⟩
  · have := congrFun he (i,false)
    simp [x] at this
  · rw [quad_eval]
    by_cases hj : j = i
    · subst j
      simp [x, hs]
    · simp [x, hj]

theorem no_rat : ¬ Solvable quad ℚ := by
  rintro ⟨x,hx,he⟩
  apply hx
  funext ⟨i,b⟩
  have h := sub_eq_zero.mp ((quad_eval x i).symm.trans (he i))
  have hy : x (i,false) = 0 := by
    by_contra hne
    have hs : IsSquare (c i : ℚ) := by
      refine ⟨x (i,true) / x (i,false), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hne), h]
    fin_cases i <;> norm_num [c] at hs
  rw [hy] at h
  simp at h
  cases b <;> assumption

theorem lift_root {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} {d : ℕ}
    (h : ‖a ^ 2 - (d : ℤ_[p])‖ < ‖2 * a‖ ^ 2) : ∃ s : Padic p, s ^ 2 = d := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (d : ℤ)
  have H : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a F.derivative‖ ^ 2 := by
    simpa [F, map_ofNat] using h
  obtain ⟨s, hs, _⟩ := hensels_lemma H
  have h' : s ^ 2 = (d : ℤ_[p]) := by simpa [F, sub_eq_zero] using hs
  exact ⟨(s : Padic p), by exact_mod_cast congrArg (fun t : ℤ_[p] ↦ (t : Padic p)) h'⟩

theorem lift_odd {p : ℕ} [pp : Fact p.Prime] (hp : p ≠ 2) (d : ℕ)
    (hd : (d : ZMod p) ≠ 0) (hs : IsSquare (d : ZMod p)) : ∃ s : Padic p, s ^ 2 = d := by
  obtain ⟨r,hr⟩ := hs
  have hr0 : r ≠ 0 := fun h ↦ hd (by simp [hr,h])
  let a : ℕ := r.val
  have ha : (a : ZMod p) = r := ZMod.natCast_zmod_val r
  have h2 : ¬p ∣ 2 := fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq pp.out Nat.prime_two).mp h)
  have hcop : p.Coprime (2*a) := (pp.out.coprime_iff_not_dvd.mpr h2).mul_right
    (pp.out.coprime_iff_not_dvd.mpr fun h ↦ hr0 (ha.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 h)))
  have hu : ‖(2 : ℤ_[p]) * (a : ℤ_[p])‖ = 1 := by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2*a)).2 hcop
  apply lift_root (a := (a : ℤ_[p]))
  rw [hu, one_pow]
  have hzero : (((a : ℤ) ^ 2 - d : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ha, hr, sq, sub_self]
  have hv := (PadicInt.norm_int_lt_one_iff_dvd (p := p) ((a : ℤ)^2 - d)).2
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
  exact_mod_cast hv

theorem local_point (p : ℕ) [pp : Fact p.Prime] : Solvable quad (Padic p) := by
  by_cases h2 : p = 2
  · subst p
    have h : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by exact_mod_cast (PadicInt.norm_p (p := 2))
    obtain ⟨s,hs⟩ := lift_root (p := 2) (a := 1) (d := 17) (by
      norm_num only [one_pow, mul_one, Nat.cast_ofNat]
      rw [show (16 : ℤ_[2]) = 2 ^ 4 by norm_num, norm_neg, norm_pow, h]
      norm_num)
    exact has_point 1 s hs
  have lift (i : Fin 3) (hn : (c i : ZMod p) ≠ 0) (hs : IsSquare (c i : ZMod p)) :
      Solvable quad (Padic p) := by
    obtain ⟨s,hs⟩ := lift_odd h2 _ hn hs
    exact has_point i s hs
  by_cases h17 : p = 17
  · subst p
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact lift 0 (by change (2 : ZMod 17) ≠ 0; decide) ⟨6, by change (2 : ZMod 17) = 6 * 6; decide⟩
  have nonzero (d : ℕ) (hd : d.Prime) (h : p ≠ d) : (d : ZMod p) ≠ 0 := fun hz ↦
    h ((Nat.prime_dvd_prime_iff_eq pp.out hd).mp ((ZMod.natCast_eq_zero_iff _ _).1 hz))
  have n2 := nonzero 2 Nat.prime_two h2
  have n17 := nonzero 17 (by decide) h17
  have n34 : ((34 : ℕ) : ZMod p) ≠ 0 := by
    rw [show (34 : ℕ) = 2*17 by decide, Nat.cast_mul]
    exact mul_ne_zero n2 n17
  -- Away from 2 and 17, multiplicativity forces at least one square residue.
  by_cases e2 : legendreSym p 2 = 1
  · exact lift 0 n2 ((legendreSym.eq_one_iff' p n2).mp e2)
  by_cases e17 : legendreSym p 17 = 1
  · exact lift 1 n17 ((legendreSym.eq_one_iff' p n17).mp e17)
  apply lift 2 n34 ((legendreSym.eq_one_iff' p n34).mp ?_)
  have h2' := (legendreSym.eq_one_or_neg_one p (a := 2) (by simpa using n2)).resolve_left e2
  have h17' := (legendreSym.eq_one_or_neg_one p (a := 17) (by simpa using n17)).resolve_left e17
  change legendreSym p (2 * 17) = 1
  rw [legendreSym.mul, h2', h17']
  norm_num

end OMA.S_mo_402633.Proof

open OMA.S_mo_402633.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402633.main) := by
  intro H
  have hr : Solvable quad ℝ := has_point 0 (Real.sqrt 2) (by
    norm_num [c])
  exact no_rat (H _ _ quad quad_hom hr local_point)
