import OMAStatements.S_mo_195653

namespace RamificationExample

open Polynomial QuadraticAlgebra
variable {k : Type} [Field k]
abbrev R (k : Type) [Field k] := Polynomial k
abbrev F (k : Type) [Field k] := RatFunc k
noncomputable abbrev t : F k := RatFunc.X
noncomputable abbrev incl : R k →+* F k := algebraMap _ _
noncomputable abbrev Ext (k : Type) [Field k] := QuadraticAlgebra (F k) RatFunc.X RatFunc.X

theorem quad_integral {S : Type*} [CommRing S] [Algebra (R k) S] {z : S}
    (hz : z^2 = algebraMap (R k) S X + algebraMap (R k) S X * z) : IsIntegral (R k) z := by
  refine ⟨X^2 - (C (X : R k) + C X * X), by monicity <;> decide, ?_⟩
  simp [hz]

theorem poly_no_root (A : R k) : A ^ 2 ≠ X + X * A := by
  intro h
  have he := congrArg (Polynomial.eval (0 : k)) h
  simp at he
  have hd : X ∣ A := X_dvd_iff.mpr (by simpa [← coeff_zero_eq_eval_zero] using he)
  obtain ⟨B,rfl⟩ := hd
  have eq : X * B^2 = 1 + X * B := by
    apply mul_left_cancel₀ (X_ne_zero (R := k))
    linear_combination h
  have e0 := congrArg (Polynomial.eval (0 : k)) eq
  simp at e0

theorem no_root (z : F k) : z^2 ≠ t + t*z := by
  intro h
  have hz := quad_integral (k := k) (z := z) (by simpa only [RatFunc.algebraMap_X] using h)
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  apply poly_no_root a
  apply RatFunc.algebraMap_injective
  simpa only [map_pow, map_add, map_mul, RatFunc.algebraMap_X] using h

local instance : Fact (∀ z : F k, z^2 ≠ t + t*z) := ⟨no_root⟩

noncomputable abbrev u : Ext k := QuadraticAlgebra.omega
noncomputable abbrev O (k : Type) [Field k] := integralClosure (Polynomial k) (Ext k)

theorem base_X : algebraMap (R k) (Ext k) X = algebraMap (F k) (Ext k) t := by
  rw [IsScalarTower.algebraMap_apply (R k) (F k) (Ext k), RatFunc.algebraMap_X]

theorem u_sq : (u : Ext k)^2 = algebraMap (R k) (Ext k) X +
    algebraMap (R k) (Ext k) X * u := by
  rw [base_X, pow_two, omega_mul_omega_eq_algebraMap]

theorem u_integral : IsIntegral (R k) (u : Ext k) := quad_integral u_sq

noncomputable def conjugation : Ext k →ₐ[R k] Ext k :=
  { starRingEnd (Ext k) with
    commutes' := fun r => by
      change star (algebraMap (F k) (Ext k) (incl r)) = _
      ext <;> simp [IsScalarTower.algebraMap_apply (R k) (F k) (Ext k)] }

variable [CharP k 2]

theorem trace_part (z : Ext k) (hz : IsIntegral (R k) z) : IsIntegral (R k) (t * z.im) := by
  have hcon : IsIntegral (R k) (star z) := hz.map conjugation
  have hh := hz.add hcon
  rw [← algebraMap_trace_eq_add_star] at hh
  have ht := (isIntegral_algebraMap_iff (algebraMap (F k) (Ext k)).injective).mp hh
  simpa only [trace_def, show (2 : F k) = 0 from CharP.cast_eq_zero _ 2, zero_mul, zero_add] using ht

omit [CharP k 2] in
theorem norm_part (z : Ext k) (hz : IsIntegral (R k) z) : IsIntegral (R k) z.norm := by
  have hcon : IsIntegral (R k) (star z) := hz.map conjugation
  have hh := hz.mul hcon
  rw [← algebraMap_norm_eq_mul_star] at hh
  exact (isIntegral_algebraMap_iff (algebraMap (F k) (Ext k)).injective).mp hh

/-- Traces of z and uz clear one factor of T in each coordinate.
Reducing the norm equation modulo T twice removes the denominators. -/
theorem coordinates (z : Ext k) (hz : IsIntegral (R k) z) :
    ∃ A B : R k, incl A = z.re ∧ incl B = z.im := by
  obtain ⟨d,hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (trace_part z hz)
  have huc := trace_part (u*z) (u_integral.mul hz)
  have htd : IsIntegral (R k) (t * incl d) := by
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨X*d, by rw [map_mul, RatFunc.algebraMap_X]⟩
  have heq : t * z.re = t * (u*z).im - t * incl d := by
    change t * z.re = t * (u*z).im - t * (algebraMap (R k) (F k) d)
    rw [hd]
    simp [u, im_mul]
    ring
  have htr : IsIntegral (R k) (t * z.re) := heq ▸ huc.sub htd
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (norm_part z hz)
  have eq : X^2 * n = c^2 + X*c*d - X*d^2 := by
    apply RatFunc.algebraMap_injective
    simp only [map_mul, map_add, map_pow, map_sub, RatFunc.algebraMap_X, hc, hd, hn, norm_def, t]
    ring
  have ec := congrArg (Polynomial.eval (0 : k)) eq
  simp at ec
  obtain ⟨a,ha⟩ := X_dvd_iff.mpr (show c.coeff 0 = 0 by simpa [coeff_zero_eq_eval_zero] using ec.symm)
  rw [ha] at eq
  have e2 : X*n = X*a^2 + X*a*d - d^2 := by
    apply mul_left_cancel₀ (X_ne_zero (R := k))
    linear_combination eq
  have ed := congrArg (Polynomial.eval (0 : k)) e2
  simp at ed
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show d.coeff 0 = 0 by simpa [coeff_zero_eq_eval_zero] using ed)
  have ht : (t : F k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨a,b,mul_left_cancel₀ ht ?_,mul_left_cancel₀ ht ?_⟩
  · simpa only [ha,map_mul,RatFunc.algebraMap_X] using hc
  · simpa only [hb,map_mul,RatFunc.algebraMap_X] using hd

noncomputable def elt (a b : R k) : O k :=
  ⟨⟨incl a,incl b⟩, by
    rw [mk_eq_add_smul_omega, Algebra.smul_def]
    change IsIntegral (R k) (algebraMap (R k) (Ext k) a + algebraMap (R k) (Ext k) b * u)
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul u_integral)⟩

theorem repr (z : O k) : ∃ a b : R k, z = elt a b := by
  obtain ⟨a,b,ha,hb⟩ := coordinates z.val z.property
  exact ⟨a,b,Subtype.ext (QuadraticAlgebra.ext ha.symm hb.symm)⟩

noncomputable def root : O k := ⟨u,u_integral⟩
noncomputable abbrev primeIdeal : Ideal (O k) := Ideal.span {root}

theorem mem_root (a b : R k) : elt a b ∈ primeIdeal ↔ X ∣ a := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨c,d,rfl⟩ := repr z
    refine ⟨d, RatFunc.algebraMap_injective k ?_⟩
    have he := congrArg (fun w : O k => w.val.re) h
    change incl a = (u * (⟨incl c, incl d⟩ : Ext k)).re at he
    simpa [omega_mul_mk, u, incl] using he
  · rintro ⟨d,rfl⟩
    refine ⟨elt (b-X*d) d, Subtype.ext ?_⟩
    change (⟨incl (X*d),incl b⟩ : Ext k) = u * ⟨_,_⟩
    rw [omega_mul_mk]
    simp [incl]

omit [CharP k 2] in
theorem one_as_elt : (1 : O k) = elt 1 0 := by
  apply Subtype.ext
  exact QuadraticAlgebra.ext (map_one _).symm (map_zero _).symm

theorem root_prime : (primeIdeal (k := k)).IsPrime := by
  refine ⟨?_,?_⟩
  · rw [Ideal.ne_top_iff_one, one_as_elt, mem_root]
    exact fun h => not_isUnit_X (isUnit_of_dvd_one h)
  · intro x y hxy
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    have hmul : elt a b * elt c d = elt (a*c+X*b*d) (a*d+b*c+X*b*d) := by
      apply Subtype.ext
      apply QuadraticAlgebra.ext <;> simp [elt,incl]
    rw [hmul, mem_root] at hxy
    rw [mem_root, mem_root]
    apply (prime_X (R := k)).dvd_or_dvd
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right X b) d)).mp hxy

theorem under_root : (primeIdeal (k := k)).under (R k) = Ideal.span {X} := by
  ext a
  have h : algebraMap (R k) (O k) a = elt a 0 := by
    apply Subtype.ext
    exact QuadraticAlgebra.ext rfl (map_zero _).symm
  change algebraMap (R k) (O k) a ∈ primeIdeal ↔ _
  rw [h, mem_root, Ideal.mem_span_singleton]

omit [CharP k 2] in
theorem root_sq : (root : O k)^2 = algebraMap (R k) (O k) X * (root + 1) := by
  apply Subtype.ext
  change (u : Ext k)^2 = algebraMap (R k) (Ext k) X * (u + 1)
  rw [u_sq]
  ring

omit [CharP k 2] in
theorem unit_root_add_one : IsUnit ((root : O k)+1) := by
  apply isUnit_iff_exists_inv.mpr
  use algebraMap (R k) (O k) X + 1 - root
  linear_combination -root_sq (k := k)

theorem index_two : (Ideal.span {(X : R k)}).ramificationIdx' (primeIdeal (k := k)) = 2 := by
  have he : Ideal.map (algebraMap (R k) (O k)) (Ideal.span {X}) = primeIdeal ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, primeIdeal, Ideal.span_singleton_pow, root_sq]
    rw [Ideal.span_singleton_mul_right_unit unit_root_add_one]
  apply Ideal.ramificationIdx'_spec (le_of_eq he)
  rw [he, primeIdeal, Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  have hne : (root : O k) ≠ 0 := by
    intro hh
    exact one_ne_zero (congrArg (fun z : O k => z.val.im) hh : (1 : F k) = 0)
  have hnu : ¬ IsUnit (root : O k) := fun h => root_prime.ne_top (Ideal.span_singleton_eq_top.mpr h)
  rw [pow_dvd_pow_iff hne hnu]
  decide

omit [CharP k 2]

noncomputable def y : Ext k := -u / algebraMap (F k) (Ext k) t

theorem t_nonzero : algebraMap (F k) (Ext k) t ≠ 0 :=
  (algebraMap (F k) (Ext k)).injective.ne (RatFunc.X_ne_zero : (t : F k) ≠ 0) |>.trans_eq (map_zero _)

theorem generates : Algebra.adjoin (F k) ({y} : Set (Ext k)) = ⊤ := by
  let S := Algebra.adjoin (F k) ({y} : Set (Ext k))
  have hy : y ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hu : (u : Ext k) ∈ S := by
    have he : -algebraMap (F k) (Ext k) t * y = u := by
      let T := algebraMap (F k) (Ext k) t
      have hn : T ≠ 0 := t_nonzero
      change -T * (-u / T) = u
      field_simp
    rw [← he]
    exact S.mul_mem (S.neg_mem (S.algebraMap_mem _)) hy
  apply top_unique
  rintro ⟨a,b⟩ _
  rw [mk_eq_add_smul_omega]
  exact S.add_mem (S.algebraMap_mem _) (S.smul_mem hu _)

theorem y_equation : (y : Ext k)^2 + y = algebraMap (F k) (Ext k) t⁻¹ := by
  rw [map_inv₀]
  let T := algebraMap (F k) (Ext k) t
  have hn : T ≠ 0 := t_nonzero
  have he : (u : Ext k)^2 = T + T * u := by simpa only [base_X] using u_sq (k := k)
  change (-u / T)^2 + (-u / T) = T⁻¹
  field_simp
  linear_combination he

end RamificationExample

open RamificationExample in
theorem OMA.solution : type_of% @OMA.S_mo_195653.main := by
  intro k _ _ _
  let : Fact (∀ z : F k, z^2 ≠ t + t*z) := ⟨no_root⟩
  refine ⟨Ext k, inferInstance, inferInstance, inferInstance, inferInstance,
    t⁻¹, y, QuadraticAlgebra.finrank_eq_two _ _, generates, y_equation,
    Polynomial.X, primeIdeal, Polynomial.irreducible_X, root_prime, ⟨root,rfl⟩, under_root, ?_⟩
  rw [index_two]
  decide
