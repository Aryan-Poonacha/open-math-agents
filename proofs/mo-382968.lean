import OMAStatements.S_mo_382968

namespace IwasawaCounterexample
open MvPowerSeries

abbrev V := Fin 2
abbrev R := MvPowerSeries V (PadicInt 2)
abbrev S := MvPowerSeries V (ZMod 2)
noncomputable abbrev red : R →+* S := MvPowerSeries.map PadicInt.toZMod
noncomputable abbrev res : R →+* ZMod 2 := constantCoeff.comp red
noncomputable local instance : Module R S := Module.compHom S red
noncomputable local instance : Module R (ZMod 2) := Module.compHom (ZMod 2) res

theorem red_two : red 2 = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc
    red 2 = C (2 : ZMod 2) := (map_ofNat red 2).trans (map_ofNat C 2).symm
    _ = 0 := by rw [h, map_zero]

theorem two_dvd {a : R} (ha : red a = 0) : (2 : R) ∣ a := by
  have hd (n : V →₀ ℕ) : (2 : PadicInt 2) ∣ coeff n a := by
    have hz : PadicInt.toZMod (coeff n a) = 0 := by
      change coeff n (red a) = 0
      rw [ha, map_zero]
    have hm : coeff n a ∈ RingHom.ker PadicInt.toZMod := hz
    simpa only [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, Nat.cast_ofNat] using hm
  choose b hb using hd
  let B : R := b
  refine ⟨B, ?_⟩
  apply MvPowerSeries.ext
  intro n
  calc
    coeff n a = 2 * coeff n B := hb n
    _ = coeff n (C (2 : PadicInt 2) * B) := (coeff_C_mul n B 2).symm
    _ = coeff n ((2 : R) * B) := by rw [map_ofNat]

noncomputable def pres : (R × R) →ₗ[R] S where
  toFun z := X (0 : V) * red z.1 + X (1 : V) * red z.2
  map_add' z w := by dsimp; simp only [map_add]; ring
  map_smul' r z := by
    change _ * red (r * z.1) + _ * red (r * z.2) = red r * _
    simp only [map_mul]
    ring

noncomputable abbrev K := LinearMap.ker pres
noncomputable abbrev A := LinearMap.range pres

theorem lin_coeff (i : V) (u v : S) :
    coeff (Finsupp.single i 1) (u * v) =
      constantCoeff u * coeff (Finsupp.single i 1) v +
      coeff (Finsupp.single i 1) u * constantCoeff v := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.sum_antidiagonal_succ, add_comm]

theorem first_const_zero (z : K) : constantCoeff (red z.val.1) = 0 := by
  have h := congrArg (coeff (Finsupp.single (0 : V) 1)) z.property
  change coeff _ (X (0 : V) * red z.val.1 + X (1 : V) * red z.val.2) = coeff _ 0 at h
  simpa [lin_coeff, coeff_index_single_X] using h

noncomputable def residue : R →ₗ[R] ZMod 2 := Module.compHom.toLinearMap res

noncomputable def functional : K →ₗ[R] ZMod 2 where
  toFun z := coeff (Finsupp.single (1 : V) 1) (red z.val.1)
  map_add' z w := by
    change coeff _ (red (z.val.1 + w.val.1)) = _
    rw [map_add, map_add]
  map_smul' r z := by
    change coeff _ (red (r * z.val.1)) = res r * _
    rw [map_mul, lin_coeff, first_const_zero, mul_zero, add_zero]
    rfl

noncomputable def s₁ : K := ⟨(-X (1 : V), X (0 : V)), by
  change X _ * red (-X _) + X _ * red (X _) = 0
  simp [red, mul_comm]⟩

noncomputable def s₂ : K := ⟨(2, 0), by
  change _ * red 2 + _ * red 0 = 0
  simp [red_two]⟩

noncomputable def s₃ : K := ⟨(0, 2), by
  change _ * red 0 + _ * red 2 = 0
  simp [red_two]⟩

theorem relation : (2 : R) • s₁ + (X (1 : V) : R) • s₂ =
    (X (0 : V) : R) • s₃ := by
  apply Subtype.ext
  apply Prod.ext
  · change 2 * (-X (1 : V) : R) + X _ * 2 = X _ * 0
    ring
  · change 2 * (X (0 : V) : R) + X _ * 0 = X _ * 2
    ring

theorem not_projective : ¬ Module.Projective R K := by
  intro proj
  obtain ⟨L, hL⟩ := Module.projective_lifting_property residue functional
    (ZMod.ringHom_surjective res)
  have h := congrArg L relation
  simp only [map_add, map_smul, smul_eq_mul] at h
  have hc := congrArg (constantCoeff (σ := V) (R := PadicInt 2)) h
  simp only [map_add, map_mul, map_ofNat, constantCoeff_X, zero_mul, add_zero] at hc
  have hz : constantCoeff (L s₁) = 0 := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  have he := LinearMap.congr_fun hL s₁
  change PadicInt.toZMod (constantCoeff (L s₁)) =
    coeff (Finsupp.single (1 : V) 1) (red (-X (1 : V))) at he
  simp [hz, red] at he

theorem pd_gt_one : 1 < CategoryTheory.projectiveDimension (ModuleCat.of R A) := by
  apply lt_of_not_ge
  intro h
  let q := pres.rangeRestrict
  have hs := LinearMap.shortExact_shortComplexKer pres.surjective_rangeRestrict
  have hp : CategoryTheory.Projective q.shortComplexKer.X₂ :=
    (IsProjective.iff_projective (R × R)).mp inferInstance
  have hd := (CategoryTheory.projectiveDimension_le_iff (ModuleCat.of R A) 1).mp h
  have hk := (hs.hasProjectiveDimensionLT_X₃_iff 0 hp).mp hd
  have hk' := (IsProjective.iff_projective (R := R) (LinearMap.ker q)).mpr
    (CategoryTheory.projective_iff_hasProjectiveDimensionLT_one.mpr hk)
  dsimp [q] at hk'
  rw [LinearMap.ker_rangeRestrict] at hk'
  exact not_projective hk'

theorem counter :
    ¬ ((∃ (w : A) (a b : R), w ≠ 0 ∧ IsRelPrime a b ∧ a • w = 0 ∧ b • w = 0) ↔
      1 < CategoryTheory.projectiveDimension (ModuleCat.of R A)) := by
  intro equiv
  obtain ⟨w, a, b, hw, hab, ha, hb⟩ := equiv.mpr pd_gt_one
  have hn : (w : S) ≠ 0 := fun h => hw (Subtype.ext h)
  have ann {r : R} (hr : r • w = 0) : (2 : R) ∣ r := by
    have h : red r * (w : S) = 0 := congrArg Subtype.val hr
    exact two_dvd ((mul_eq_zero.mp h).resolve_right hn)
  have hunit := (hab (ann ha) (ann hb)).map red
  simp only [red_two, not_isUnit_zero] at hunit

theorem torsion : Module.IsTorsion R A := by
  intro w
  have hn : (2 : R) ≠ 0 := by
    intro he
    have hh := congrArg (constantCoeff (σ := V) (R := PadicInt 2)) he
    norm_num only [map_ofNat, map_zero] at hh
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero hn⟩, Subtype.ext ?_⟩
  change red 2 * (w : S) = 0
  rw [red_two, zero_mul]

theorem fails : ¬ (type_of% @OMA.S_mo_382968.main) := by
  intro h
  exact counter (h 2 2 (by decide) (ModuleCat.of R A) inferInstance torsion)

end IwasawaCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382968.main) := by
  exact IwasawaCounterexample.fails
