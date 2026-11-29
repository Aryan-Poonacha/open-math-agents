import OMAStatements.S_mo_330926

namespace OMA.P_mo_330926

/-- Membership of the image of `x` in the image of `R_P`, with denominators cleared. -/
theorem local_mem {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] (x : FractionRing R)
    (h : LocalizedModule.mkLinearMap P.primeCompl (FractionRing R) x ∈
      LinearMap.range (IsLocalizedModule.map P.primeCompl
        (LocalizedModule.mkLinearMap P.primeCompl R)
        (LocalizedModule.mkLinearMap P.primeCompl (FractionRing R))
        (Algebra.linearMap R (FractionRing R)))) :
    ∃ t ∈ P.primeCompl, ∃ c : R, algebraMap R (FractionRing R) t * x
      = algebraMap R (FractionRing R) c := by
  obtain ⟨y, hy⟩ := h
  induction y with
  | h b s =>
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk', ← IsLocalizedModule.mk_eq_mk',
      LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at hy
    obtain ⟨t, ht⟩ := hy
    refine ⟨(t : R) * (s : R), P.primeCompl.mul_mem t.2 s.2, (t : R) * b, ?_⟩
    simp only [Submonoid.smul_def, Algebra.smul_def, Algebra.linearMap_apply, one_smul] at ht
    rw [map_mul, map_mul, mul_assoc]
    exact ht.symm

end OMA.P_mo_330926

open OMA.P_mo_330926 in
theorem OMA.solution : type_of% @OMA.S_mo_330926.main := by
  intro R _ _ x
  constructor
  · rintro ⟨r, rfl⟩ d _ P _ _
    exact ⟨LocalizedModule.mkLinearMap P.primeCompl R r, IsLocalizedModule.map_apply _ _ _ _ r⟩
  · intro h
    by_contra hx
    obtain ⟨a, u, hau⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) x
    have hxu : x * algebraMap R (FractionRing R) u = algebraMap R (FractionRing R) a := by
      rw [← hau]
      exact IsLocalization.mk'_spec _ a u
    have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
      IsLocalization.injective (FractionRing R) (le_refl (nonZeroDivisors R))
    -- the class of `a` modulo `u` is nonzero
    have ha : Ideal.Quotient.mk (Ideal.span {(u : R)}) a ≠ 0 := by
      intro h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨c, hc⟩ := h0
      apply hx
      refine ⟨c, ?_⟩
      have hu0 : algebraMap R (FractionRing R) u ≠ 0 := by
        intro hz
        have h1 : (u : R) = 0 := hinj (by rw [hz, map_zero])
        have h2 := u.2
        rw [h1] at h2
        have h3 : (1 : R) = 0 := by
          have := (mem_nonZeroDivisors_iff.mp h2).1 1 (by simp)
          exact this
        apply hx
        refine ⟨0, ?_⟩
        have h4 : (1 : FractionRing R) = 0 := by
          rw [← map_one (algebraMap R (FractionRing R)), h3, map_zero]
        calc algebraMap R (FractionRing R) 0 = 0 := map_zero _
          _ = x * 0 := (mul_zero x).symm
          _ = x * 1 := by rw [h4]
          _ = x := mul_one x
      have hunit : IsUnit (algebraMap R (FractionRing R) u) :=
        IsLocalization.map_units (FractionRing R) u
      apply hunit.mul_right_cancel
      rw [hxu, hc, map_mul, mul_comm]
    obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Ideal.Quotient.mk (Ideal.span {(u : R)}) a) ha
    have := hP.isPrime
    obtain ⟨t, ht, c, hc⟩ := local_mem P x (h u u.2 P hP)
    -- clear the denominator `u`
    have h1 : algebraMap R (FractionRing R) (t * a) = algebraMap R (FractionRing R) (c * u) := by
      rw [map_mul, map_mul, ← hc, ← hxu]
      ring
    have h2 : t * a = c * u := hinj h1
    have h3 : t ∈ (⊥ : Submodule R (R ⧸ Ideal.span {(u : R)})).colon
        {Ideal.Quotient.mk (Ideal.span {(u : R)}) a} := by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      show Ideal.Quotient.mk (Ideal.span {(u : R)}) (t * a) = 0
      rw [h2, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c, mul_comm _ _⟩
    exact ht (hle h3)
