import OMAStatements.S_mo_24066

private theorem agreeUpToSign {U : Type*} [CommRing U] [IsLocalRing U]
    (f g : ℝ →+* U) (x : ℝ) (n : ℕ) (hx : x ≠ 0) (hsq : x^2 = n) :
    f x = g x ∨ f x = -g x := by
  have hsq' : f x ^ 2 = g x ^ 2 := by rw [← map_pow, ← map_pow, hsq, map_natCast, map_natCast]
  have hprod : (f x - g x) * (f x + g x) = 0 := by linear_combination hsq'
  have hunit : IsUnit ((f x - g x) + (f x + g x)) := by
    have hu := (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx)).map f
    rw [map_mul, map_ofNat] at hu
    convert hu using 1 <;> ring
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hunit with h | h
  · right
    exact eq_neg_of_add_eq_zero_left (h.mul_right_eq_zero.mp hprod)
  · left
    exact sub_eq_zero.mp (h.mul_left_eq_zero.mp hprod)

private theorem fixedIrrational {U : Type*} [CommRing U] [IsLocalRing U] (f g : ℝ →+* U) :
    ∃ x : ℝ, Irrational x ∧ f x = g x := by
  have h2 := agreeUpToSign f g (Real.sqrt 2) 2 (by positivity) (by norm_num)
  have h3 := agreeUpToSign f g (Real.sqrt 3) 3 (by positivity) (by norm_num)
  rcases h2 with h2 | h2
  · exact ⟨_, irrational_sqrt_two, h2⟩
  rcases h3 with h3 | h3
  · exact ⟨_, by simpa using Nat.prime_three.irrational_sqrt, h3⟩
  refine ⟨Real.sqrt 2 * Real.sqrt 3, ?_, by simp [map_mul, h2, h3]⟩
  rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num only [show (2:ℝ)*3=6 by norm_num]

private def fixedField {U : Type*} [CommRing U] (f g : ℝ →+* U) : Subfield ℝ :=
  { f.eqLocus g with
    inv_mem' := by
      intro x hx
      change f x = g x at hx
      change f x⁻¹ = g x⁻¹
      by_cases h : x = 0
      · simp [h]
      apply left_inv_eq_right_inv (a := f x)
      · rw [← map_mul, inv_mul_cancel₀ h, map_one]
      · rw [hx, ← map_mul, mul_inv_cancel₀ h, map_one] }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24066.main) := by
  intro h
  let i : ℚ →+* ℝ := Rat.castHom ℝ
  obtain ⟨U,f,g,hU,_,_,_,lift⟩ := h (CommRingCat.of ℚ) (CommRingCat.of ℝ)
    (by infer_instance) (by infer_instance) i (by infer_instance) (by
      intro T _ a b _ _ hab
      exact RingHom.ext (fun x => i.injective (DFunLike.congr_fun hab x)))
  let K := fixedField f g
  obtain ⟨x,hx,heq⟩ := fixedIrrational f g
  have heq' : f.comp K.subtype = g.comp K.subtype :=
    RingHom.ext (fun z => z.property)
  obtain ⟨k,⟨_,hk⟩,_⟩ := lift (CommRingCat.of K) (by infer_instance) K.subtype
    (by infer_instance) heq'
  let z : K := ⟨x,heq⟩
  exact hx ⟨k z, DFunLike.congr_fun hk z⟩
