import OMAStatements.S_mo_483756

open Polynomial IntermediateField Ideal Set
open scoped Polynomial NumberField

noncomputable section

private def quartic (A : Type*) [CommRing A] : A[X] := X ^ 4 - C 2

private theorem quartic_irred {k : Type} [Field k]
    (hpos : ¬ IsSquare (2 : k)) (hneg : ¬ IsSquare (-2 : k)) : Irreducible (quartic k) := by
  change Irreducible (X ^ (2 * 2) - C (2 : k))
  apply X_pow_mul_sub_C_irreducible
  · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    exact hpos ⟨b, by simpa [pow_two] using hb.symm⟩
  intro E _ _ x hx
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have hi : IsIntegral k x := minpoly.ne_zero_iff.mp (by rw [hx]; exact X_pow_sub_C_ne_zero (by decide) _)
  have hnorm : Algebra.norm k (AdjoinSimple.gen k x) = -2 := by
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
    rw [adjoin.powerBasis_gen, adjoin.powerBasis_dim, minpoly_gen, hx] at H
    simpa using H
  have hh := congrArg (Algebra.norm k) hb
  rw [map_pow, hnorm] at hh
  exact hneg ⟨_, by simpa [pow_two] using hh.symm⟩

private theorem quartic_reducible {k : Type} [Field k] {a b : k}
    (ha : a ^ 2 = 2*b) (hb : b ^ 2 = -2) : ¬ Irreducible (quartic k) := by
  let q (c : k) : k[X] := X^2 + C c * X + C b
  have hn (c : k) : ¬ IsUnit (q c) := by
    apply not_isUnit_of_natDegree_pos
    have h := natDegree_quadratic (a := (1 : k)) (b := c) (c := b) one_ne_zero
    rw [C_1, one_mul] at h
    exact h ▸ (by decide : 0 < 2)
  have H : quartic k = q a * q (-a) := by
    have hA := congrArg (C : k →+* k[X]) ha
    have hB := congrArg (C : k →+* k[X]) hb
    simp only [map_pow, map_mul, map_ofNat, map_neg] at hA hB
    dsimp [quartic, q]
    rw [map_neg, map_ofNat]
    linear_combination X^2 * hA - hB
  intro hir
  exact (hir.isUnit_or_isUnit H).elim (hn a) (hn (-a))

private theorem quartic_mod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Irreducible (quartic (ZMod p)) ↔ p % 8 = 5 := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have hplus := ZMod.exists_sq_eq_two_iff (p := p) hp2
  have hminus := ZMod.exists_sq_eq_neg_two_iff (p := p) hp2
  constructor
  · intro hir
    have hn : ¬ IsSquare (2 : ZMod p) := by
      rintro ⟨b,hb⟩
      exact pow_ne_of_irreducible_X_pow_sub_C hir (show 2 ∣ 4 by decide)
        (by decide) b (by simpa [pow_two] using hb.symm)
    by_contra h5
    have h3 : p % 8 = 3 := by have := mt hplus.mpr hn; omega
    obtain ⟨b,hb⟩ := hminus.mpr (Or.inr h3)
    have hn1 : ¬ IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]; omega
    have hex (c : ZMod p) : IsSquare c ∨ IsSquare (-c) := by
      by_contra! h
      have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hn1
      have h2 := quadraticChar_neg_one_iff_not_isSquare.mpr h.1
      have h3 := quadraticChar_neg_one_iff_not_isSquare.mpr h.2
      rw [← neg_one_mul c, map_mul, h1, h2] at h3
      norm_num at h3
    rcases hex (2*b) with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact quartic_reducible (a := a) (b := b) (by simpa [pow_two] using ha.symm)
        (by simpa [pow_two] using hb.symm) hir
    · exact quartic_reducible (a := a) (b := -b) (by simpa [pow_two] using ha.symm)
        (by simpa [pow_two] using hb.symm) hir
  · intro h5
    apply quartic_irred
    · rw [hplus]; omega
    · rw [hminus]; omega

private theorem quartic_monic (A : Type*) [CommRing A] [Nontrivial A] :
    (quartic A).Monic := monic_X_pow_sub_C _ (by decide)

private theorem quartic_integral_iff (K : Type) [Field K] [NumberField K]
    (θ : NumberField.RingOfIntegers K) (hm : minpoly ℤ θ = quartic ℤ)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hpow : θ^4 = 2)
    (p : ℕ) [hp : Fact p.Prime] :
    (span {(p : NumberField.RingOfIntegers K)}).IsPrime ↔ p % 8 = 5 := by
  let O := NumberField.RingOfIntegers K
  by_cases h2 : p = 2
  · subst p
    norm_num only
    apply iff_false_intro
    intro H
    have hpr : Prime (2 : O) := (span_singleton_prime (by norm_num)).mp H
    have hd : (2 : O) ∣ θ^4 := hpow ▸ dvd_refl _
    obtain ⟨b, hb⟩ := hpr.dvd_of_dvd_pow hd
    have he : (2:O) * (8*b^4) = 2 * 1 := by
      rw [hb, mul_pow] at hpow
      linear_combination hpow
    have h1 : (8:O)*b^4 = 1 := mul_left_cancel₀ (by norm_num : (2:O) ≠ 0) he
    apply hpr.not_isUnit
    apply isUnit_of_dvd_one
    exact ⟨4*b^4, by rw [← h1]; ring⟩
  have hcond : (8:O) ∈ conductor ℤ θ := by
    have hd : aeval θ (derivative (minpoly ℤ θ)) ∈ conductor ℤ θ := by
      apply (Ideal.mul_le_left : conductor ℤ θ * differentIdeal ℤ O ≤ conductor ℤ θ)
      rw [conductor_mul_differentIdeal ℤ ℚ K θ hgen]
      exact mem_span_singleton_self _
    have hh := (conductor ℤ θ).mul_mem_left θ hd
    rw [hm] at hh
    have he : θ * (aeval θ) (derivative (quartic ℤ)) = 8 := by
      norm_num [quartic, derivative_pow]
      rw [show (aeval θ) (4 : ℤ[X]) = 4 from map_ofNat _ _]
      linear_combination 4 * hpow
    exact he ▸ hh
  have hex : RingOfIntegers.exponent θ ∣ 8 := by
    apply Int.natCast_dvd_natCast.mp
    rw [← Ideal.mem_span_singleton]
    change (8:ℤ) ∈ Ideal.span {(Ideal.absNorm ((conductor ℤ θ).under ℤ) : ℤ)}
    rw [Int.ideal_span_absNorm_eq_self]
    change algebraMap ℤ O 8 ∈ conductor ℤ θ
    simpa only [map_ofNat] using hcond
  have hn : ¬ p ∣ RingOfIntegers.exponent θ := by
    intro hd
    have h8 := hd.trans hex
    have htwo : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2^3 by exact h8)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp htwo)
  let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan hn
  rw [← Ideal.Quotient.isDomain_iff_prime, ← e.toMulEquiv.isDomain_iff,
    Ideal.Quotient.isDomain_iff_prime]
  have he : Polynomial.map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) = quartic (ZMod p) := by
    simp [hm, quartic, C_ofNat]
  rw [he, span_singleton_prime (quartic_monic (ZMod p)).ne_zero, ← irreducible_iff_prime]
  exact quartic_mod p h2

private theorem quartic_rat_irreducible : Irreducible (quartic ℚ) := by
  apply quartic_irred
  · change ¬ IsSquare ((2:ℕ) : ℚ)
    rw [Rat.isSquare_natCast_iff]
    exact (Nat.prime_iff.mp Nat.prime_two).not_isSquare
  · rintro ⟨x,hx⟩
    nlinarith [sq_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_483756.main := by
  intro H
  let r := Real.sqrt (Real.sqrt 2)
  have hsq : r ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr : r^4 = 2 := by rw [show 4 = 2*2 by decide, pow_mul, hsq, Real.sq_sqrt (by norm_num)]
  have hae : aeval r (quartic ℚ) = 0 := by simp [quartic, hr]
  have hm := minpoly.eq_of_irreducible_of_monic quartic_rat_irreducible hae (quartic_monic ℚ)
  have hi : IsIntegral ℚ r := ⟨_, quartic_monic ℚ, hae⟩
  let K := ℚ⟮r⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  let : NumberField K := {}
  let a : K := AdjoinSimple.gen ℚ r
  have ha : a ^ 4 = 2 := Subtype.ext hr
  have hz : IsIntegral ℤ a := ⟨quartic ℤ, quartic_monic ℤ, by simp [quartic, ha]⟩
  let θ : NumberField.RingOfIntegers K := ⟨a,hz⟩
  have hf : minpoly ℚ a = quartic ℚ := (minpoly_gen ℚ r).trans hm.symm
  have hθ : minpoly ℤ θ = quartic ℤ := by
    rw [← minpoly.algebraMap_eq (NumberField.RingOfIntegers.coe_injective (K := K))]
    change minpoly ℤ a = _
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, hf]
    simp [quartic, C_ofNat]
  have haG : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    (adjoin.powerBasis hi).adjoin_gen_eq_top
  have hp (p : ℕ) (h : p.Prime) :=
    @quartic_integral_iff K _ _ θ hθ haG (Subtype.ext ha) p ⟨h⟩
  have hc := H K ⟨5, by decide, (hp 5 (by decide)).mpr rfl⟩
    ⟨8, by decide, {(5 : ZMod 8)}, fun p h => by
      change (span {(p : NumberField.RingOfIntegers K)}).IsPrime ↔ (p : ZMod 8) = 5
      rw [hp p h]
      exact (ZMod.natCast_eq_natCast_iff' p 5 8).symm⟩
  have hsplit := (hc.1.to_normal.splits a).map (algebraMap K ℝ)
  rw [hf] at hsplit
  have hs : (quartic ℝ).Splits := by simpa [quartic, C_ofNat] using hsplit
  have hd : (X^2 + C (Real.sqrt 2)) ∣ quartic ℝ := by
    refine ⟨X^2 - C (Real.sqrt 2), ?_⟩
    have h := congrArg (C : ℝ →+* ℝ[X]) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    simp only [map_pow, map_ofNat] at h
    dsimp [quartic]; rw [map_ofNat]
    linear_combination h
  obtain ⟨z,hz⟩ := (hs.of_dvd (quartic_monic ℝ).ne_zero hd).exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide : 0 < 2)]; decide)
  simp at hz
  nlinarith [sq_nonneg z, Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
