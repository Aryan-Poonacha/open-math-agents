import OMAStatements.S_mo_334644
open Polynomial

private noncomputable def geomPoly {K : Type*} [Field K] (g : K) (d : ℕ) : K[X] :=
  ∏ i ∈ Finset.range d, (X - C (g ^ i))

private theorem geom_shift {K : Type*} [Field K] (g : K) (d : ℕ) :
    (C g * X - C (g ^ d)) * (geomPoly g d).comp (C g * X) =
      C (g ^ d) * ((C g * X - 1) * geomPoly g d) := by
  induction d with
  | zero => simp [geomPoly]
  | succ d ih =>
    have h : geomPoly g (d + 1) = geomPoly g d * (X - C (g ^ d)) := by
      simp [geomPoly, Finset.prod_range_succ]
    rw [h, mul_comp, sub_comp, X_comp, C_comp]
    calc
      _ = (C g * X - C (g ^ (d+1))) *
        ((C g * X - C (g ^ d)) * (geomPoly g d).comp (C g * X)) := by ring
      _ = _ := by rw [ih, pow_succ, map_mul]; ring

private theorem geom_coeff {K : Type*} [Field K] {g : K} (hg : g ≠ 0)
    {d k t : ℕ} (hd : d = k + 1 + t) :
    (1 - g ^ (t+1)) * (geomPoly g d).coeff k =
      (g^d - g^t) * (geomPoly g d).coeff (k+1) := by
  have h := congrArg (fun p : K[X] => p.coeff (k+1)) (geom_shift g d)
  simp only [sub_mul, mul_assoc, one_mul, coeff_sub, coeff_C_mul, coeff_X_mul,
    comp_C_mul_X_coeff] at h
  have he : g^d = g^k*g*g^t := by rw [hd, pow_add, pow_succ]
  rw [he, pow_succ] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hg) hg)
  rw [he, pow_succ]
  linear_combination h

private theorem quotient_size {K : Type*} [Field K] {p f A R : K[X]} {d j : ℕ}
    (h : p = A*f+R) (hp : p.natDegree = d+j) (hf : f.natDegree = d)
    (hr : R.natDegree < d) : A.natDegree = j := by
  have he : A*f = p-R := by rw [h]; ring
  have hn : (A*f).natDegree = d+j := by
    rw [he, natDegree_sub_eq_left_of_natDegree_lt (by omega), hp]
  have ha : A ≠ 0 := by rintro rfl; simp at hn; omega
  have hnz : f ≠ 0 := by rintro rfl; simp at hf; omega
  rw [natDegree_mul ha hnz, hf] at hn
  omega

private theorem iter_degree {K : Type*} [Field K] [CharZero K] (p : K[X]) (k : ℕ) :
    (derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', natDegree_derivative, ih]; omega

private theorem incompatible {K : Type*} [Field K] [CharZero K] (n : ℕ) (g a b G : K)
    (hg : g ≠ 1) (ha : a ≠ 0) (hG : G ≠ 1)
    (e₁ : b * (n+3 : K) * (1-g) = a*(G-1))
    (e₂ : b * (n+2 : K) * (1-g^2) = 2*a*(G-g))
    (e₃ : b * (n+1 : K) * (1-g^3) = 3*a*(G-g^2)) : False := by
  have hb : b ≠ 0 := by
    intro z
    rw [z, zero_mul, zero_mul] at e₁
    exact mul_ne_zero ha (sub_ne_zero.mpr hG) e₁.symm
  have h1 : 1-g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  have h2 : b*((n+2 : K)*(1+g)-2*(n+3)) = 2*a := by
    apply mul_left_cancel₀ h1
    linear_combination e₂ - 2*e₁
  have h3 : b*((n+1 : K)*(1+g+g^2)-3*(n+3)) = 3*a*(1+g) := by
    apply mul_left_cancel₀ h1
    linear_combination e₃ - 3*e₁
  have hz : b*(n+4 : K)*(1-g)^2 = 0 := by
    linear_combination 3*(1+g)*h2 - 2*h3
  have hn : (n+4 : K) ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero hb hn) (pow_ne_zero _ h1) hz

private theorem exclude_linear {K : Type*} [Field K] [CharZero K] {g : K}
    (hg : g ≠ 0) (horder : ∀ j : ℕ, 0 < j → g ^ j ≠ 1)
    {d m : ℕ} (hmd : m + 3 ≤ d)
    (hf : (geomPoly g d).natDegree = d)
    {a b B : K} (ha : a ≠ 0)
    (hder : ∀ k : ℕ, m ≤ k →
      (a*(geomPoly g d).coeff k + b*(geomPoly g d).coeff (k+1))*((k : K)+1) =
        B*(geomPoly g d).coeff k) : False := by
  let f := geomPoly g d
  have htop : f.coeff d ≠ 0 := by
    have hn : f ≠ 0 := (monic_prod_X_sub_C (fun i : ℕ => g^i) (Finset.range d)).ne_zero
    change f.natDegree = d at hf
    rw [← hf, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hupper : f.coeff (d+1) = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [f]; omega)
  have hd := hder d (by omega)
  change (a*f.coeff d + b*f.coeff (d+1))*_ = B*f.coeff d at hd
  rw [hupper, mul_zero, add_zero] at hd
  have hB : B = a*(d+1 : K) := by
    apply mul_right_cancel₀ htop
    linear_combination -hd
  have nonzero (k t : ℕ) (he : d = k+1+t) (hn : f.coeff (k+1) ≠ 0) :
      f.coeff k ≠ 0 := by
    intro z
    have hc := geom_coeff hg he
    change (1-g^(t+1))*f.coeff k = (g^d-g^t)*f.coeff (k+1) at hc
    rw [z, mul_zero] at hc
    have hne : g^d ≠ g^t := by
      rw [he, pow_add]
      intro h
      apply horder (k+1) (by omega)
      apply mul_right_cancel₀ (pow_ne_zero t hg)
      simpa using h
    exact mul_ne_zero (sub_ne_zero.mpr hne) hn hc.symm
  have combine (k t : ℕ) (he : d = k+1+t) (hk : m ≤ k) (hn : f.coeff (k+1) ≠ 0) :
      b*((k : K)+1)*(1-g^(t+1)) = ((t : K)+1)*a*(g^d-g^t) := by
    have hD := hder k hk
    change (a*f.coeff k + b*f.coeff (k+1))*_ = B*f.coeff k at hD
    have hc := geom_coeff hg he
    change (1-g^(t+1))*f.coeff k = (g^d-g^t)*f.coeff (k+1) at hc
    have hcst : (d : K) = k + 1 + t := by exact_mod_cast he
    rw [hB, hcst] at hD
    apply mul_right_cancel₀ hn
    linear_combination (1-g^(t+1))*hD + ((t : K)+1)*a*hc
  obtain ⟨n, hn⟩ : ∃ n, d = n+3 := ⟨d-3, by omega⟩
  have htop' : f.coeff ((n+2)+1) ≠ 0 := by simpa only [hn] using htop
  have hn2 := nonzero (n+2) 0 (by omega) htop'
  have hn1 := nonzero (n+1) 1 (by omega) hn2
  have e1 := combine (n+2) 0 (by omega) (by omega) htop'
  have e2 := combine (n+1) 1 (by omega) (by omega) hn2
  have e3 := combine n 2 (by omega) (by omega) hn1
  apply incompatible n g a b (g^d) (by simpa using horder 1 (by decide)) ha (horder d (by omega))
  · push_cast at e1
    linear_combination e1
  · push_cast at e2
    linear_combination e2
  · push_cast at e3
    linear_combination e3

theorem OMA.solution : type_of% @OMA.S_mo_334644.main := by
  intro K _ _ g hg horder d m hd hm hmd
  let f := geomPoly g d
  have hf : f.natDegree = d := by
    dsimp [f, geomPoly]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (g^i))]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hf
    omega
  constructor
  · refine ⟨1, one_ne_zero, natDegree_one, ?_⟩
    intro k hk h
    omega
  · intro q hq
    obtain ⟨Q, hQ, hq, hp⟩ := hq
    cases q with
    | zero => exact le_rfl
    | succ q =>
      exfalso
      have hall (k : ℕ) (hk : k ≤ q+1) : ∃ P R : K[X],
          (derivative^[k]) (Q*f) = P*f+R ∧ R.degree < (m : WithBot ℕ) := by
        cases k with
        | zero => exact ⟨Q, 0, by simp, by simp⟩
        | succ k => exact hp _ (by omega) hk
      obtain ⟨A,R,heR,hR⟩ := hall q (by omega)
      obtain ⟨B,S,heS,hS⟩ := hall (q+1) le_rfl
      have hdeg (k : ℕ) : (derivative^[k] (Q*f)).natDegree = q+1+d-k := by
        rw [iter_degree, natDegree_mul hQ hf0, hq, hf]
      have hsmall (r : K[X]) (hr : r.degree < (m : WithBot ℕ)) : r.natDegree < d := by
        by_cases hz : r = 0
        · simp [hz, hd]
        · have := (natDegree_lt_iff_degree_lt hz).2 hr
          omega
      have hA : A.natDegree = 1 := quotient_size heR (by rw [hdeg]; omega) hf (hsmall R hR)
      have hB : B.natDegree = 0 := quotient_size heS (by rw [hdeg]; omega) hf (hsmall S hS)
      have ha : A.coeff 1 ≠ 0 := by
        rw [← hA, coeff_natDegree, leadingCoeff_ne_zero]
        intro hz
        simp [hz] at hA
      apply exclude_linear hg horder (m := m) (by omega) hf (a := A.coeff 1)
        (b := A.coeff 0) (B := B.coeff 0) ha
      intro k hk
      have h := heS
      rw [Function.iterate_succ_apply', heR, eq_X_add_C_of_natDegree_le_one hA.le,
        eq_C_of_natDegree_eq_zero hB] at h
      have hc := congrArg (fun p : K[X] => p.coeff k) h
      have hrzero : R.coeff (k+1) = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR (WithBot.coe_le_coe.mpr (show m ≤ k+1 by omega)))
      have hszero : S.coeff k = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hS (WithBot.coe_le_coe.mpr hk))
      simpa only [coeff_derivative, add_mul, mul_assoc, coeff_add, coeff_C_mul,
        coeff_X_mul, hrzero, hszero, add_zero] using hc
