import OMAStatements.S_mo_414865

open Polynomial
open scoped Polynomial

private abbrev QPolynomial := ℚ[X]
private abbrev Laurent := Localization.Away (X : QPolynomial)

private noncomputable def cusp : Subalgebra ℚ QPolynomial where
  carrier := {f | f.derivative.eval 1 = 0}
  algebraMap_mem' r := by change (C r).derivative.eval 1 = 0; simp
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := by
    change (f+g).derivative.eval 1 = 0
    change f.derivative.eval 1 = 0 at hf
    change g.derivative.eval 1 = 0 at hg
    simp [hf,hg]
  mul_mem' {f g} hf hg := by
    change (f*g).derivative.eval 1 = 0
    change f.derivative.eval 1 = 0 at hf
    change g.derivative.eval 1 = 0 at hg
    simp [derivative_mul,hf,hg]

private noncomputable def inc : cusp →+* Laurent := (algebraMap QPolynomial Laurent).comp cusp.val.toRingHom
private noncomputable def atZero : cusp →+* ℚ := (evalRingHom 0).comp cusp.val.toRingHom

private theorem cuspIntegral : Algebra.IsIntegral cusp QPolynomial := by
  constructor
  intro f
  let c := C (f.eval 1)
  have hc : c ∈ cusp := cusp.algebraMap_mem (f.eval 1)
  have hs : (f-c)^2 ∈ cusp := by
    change (derivative ((f-c)^2)).eval 1 = 0
    simp [derivative_pow,c]
  have h₁ : IsIntegral cusp ((f-c)^2) :=
    isIntegral_algebraMap (R := cusp) (A := QPolynomial) (x := ⟨_,hs⟩)
  have h₂ : IsIntegral cusp c :=
    isIntegral_algebraMap (R := cusp) (A := QPolynomial) (x := ⟨_,hc⟩)
  simpa using (IsIntegral.of_pow (by decide : 0 < 2) h₁).add h₂

private theorem cuspDimLE : Ring.DimensionLEOne cusp := by
  have := cuspIntegral
  have hbot : Ideal.comap (algebraMap cusp QPolynomial) ⊥ = ⊥ :=
    Ideal.comap_bot_of_injective _ Subtype.val_injective
  constructor
  intro p hp0 hp
  obtain ⟨q, _, hq, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal QPolynomial)
    (hbot.le.trans bot_le)
  have hq0 : q ≠ ⊥ := by
    intro h
    exact hp0 (he.symm.trans (h ▸ hbot))
  have := hq.isMaximal hq0
  rw [←he]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q

private theorem dimOne {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    {f : R} (hf : f ≠ 0) (hnu : ¬ IsUnit f) : ringKrullDim R = 1 := by
  apply eq_of_le_of_not_lt
  · exact (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R))
  · intro h
    have h' : ringKrullDim R ≤ 0 := Order.le_of_lt_succ h
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by simpa using h')
    exact hnu (isUnit_iff_exists_inv.mpr (Ring.KrullDimLE.isField_of_isDomain.mul_inv_cancel hf))

private theorem noUnit (b : cusp) (h : atZero b = 0) : ¬ IsUnit (inc b) := by
  intro hu
  obtain ⟨n,hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := Laurent) (X : QPolynomial)).mp hu
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow (prime_X (R := ℚ)) n).mp hn
  obtain ⟨u,he⟩ := hi.symm
  obtain ⟨c,hc,hu'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have he' : b.val = C c * X^i := by rw [mul_comm,hu']; exact he.symm
  have hder := b.property
  change b.val.derivative.eval 1 = 0 at hder
  rw [he'] at hder
  have hm : c * (i:ℚ) = 0 := by simpa [derivative_C_mul,derivative_X_pow] using hder
  have hi0 : i = 0 := by exact_mod_cast (mul_eq_zero.mp hm).resolve_left hc.ne_zero
  change b.val.eval 0 = 0 at h
  rw [he',hi0] at h
  exact hc.ne_zero (by simpa using h)

private noncomputable def f₂ : cusp := ⟨X^2-2*X, by
  change (derivative (X^2-2*X : QPolynomial)).eval 1 = 0
  norm_num [derivative_mul,derivative_X_pow]⟩

private noncomputable def f₃ : cusp := ⟨X^3-3*X, by
  change (derivative (X^3-3*X : QPolynomial)).eval 1 = 0
  norm_num [derivative_mul,derivative_X_pow]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414865.main) := by
  intro h
  have hX : (X : QPolynomial) ≠ 0 := X_ne_zero
  have hinj := IsLocalization.injective Laurent (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  have : IsDomain Laurent := IsLocalization.Away.isDomain Laurent hX
  have : IsDedekindDomain Laurent := IsLocalization.isDedekindDomain QPolynomial
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX) Laurent
  have := cuspDimLE
  have hi : Function.Injective inc := hinj.comp Subtype.val_injective
  have hf₂ : atZero f₂ = 0 := by change (X^2-2*X : QPolynomial).eval 0 = 0; simp
  have hf₃ : atZero f₃ = 0 := by change (X^3-3*X : QPolynomial).eval 0 = 0; simp
  have hfne : f₂ ≠ 0 := by
    intro he
    have he' := congrArg (fun b : cusp => b.val.eval 1) he
    norm_num [f₂] at he'
  have hu := noUnit f₂ hf₂
  have hdB := dimOne hfne (fun h => hu (h.map inc))
  have hdA := dimOne (show inc f₂ ≠ 0 from fun h => hfne (hi (h.trans inc.map_zero.symm))) hu
  obtain ⟨P,hP,hcom⟩ := (h cusp Laurent inc hi hdB hdA (RingHom.ker atZero)
    (RingHom.ker_isPrime atZero)).mpr (fun b hb => noUnit b hb)
  have mem (b : cusp) (hb : atZero b = 0) : inc b ∈ P := by
    change b ∈ P.comap inc
    rw [hcom]
    exact hb
  have hm := P.sub_mem (mem f₃ hf₃) (P.mul_mem_left (algebraMap QPolynomial Laurent (X+2)) (mem f₂ hf₂))
  have he : inc f₃ - algebraMap QPolynomial Laurent (X+2) * inc f₂ = algebraMap QPolynomial Laurent X := by
    change algebraMap QPolynomial Laurent (X^3-3*X) - algebraMap QPolynomial Laurent (X+2) *
      algebraMap QPolynomial Laurent (X^2-2*X) = _
    rw [←map_mul, ←map_sub]
    congr 1
    ring
  rw [he] at hm
  exact hP.ne_top (P.eq_top_of_isUnit_mem hm (IsLocalization.Away.algebraMap_isUnit X))
