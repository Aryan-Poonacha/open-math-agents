import OMAStatements.S_mo_354588

open OMA.S_mo_354588 Polynomial IsLocalRing
open scoped Polynomial

namespace ResidueExample

abbrev R := Polynomial ℤ
abbrev F := GaloisField 2 2

lemma outside : ∃ t : F, t ∉ Set.range (algebraMap (ZMod 2) F) := by
  by_contra! h
  have sur : Function.Surjective (algebraMap (ZMod 2) F) := h
  have card := Nat.card_le_card_of_surjective _ sur
  rw [GaloisField.card 2 2 (by decide), Nat.card_zmod] at card
  omega

noncomputable def ev (t : F) : R →+* F := eval₂RingHom (Int.castRingHom F) t
noncomputable def scale : R →+* R := compRingHom (C 2 * X)

lemma scale_inj : Function.Injective scale := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change p.comp (C 2 * X) = 0 at hp
  rcases comp_eq_zero_iff.mp hp with h | ⟨_,h⟩
  · exact h
  · have eq := congrArg (fun p : R => p.coeff 1) h
    norm_num at eq

lemma ev_scale (t : F) (p : R) :
    ev t (scale p) = algebraMap (ZMod 2) F ((p.coeff 0 : ℤ) : ZMod 2) := by
  change eval₂ (Int.castRingHom F) t (p.comp (C 2*X)) = _
  rw [eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
  have e : (Int.castRingHom F) 2 = 0 := by
    change (2:F) = 0
    exact CharP.cast_eq_zero F 2
  simp [e, Polynomial.eval₂_at_apply]

noncomputable def Q (t : F) := RingHom.ker (ev t)
noncomputable def P (t : F) := (Q t).comap scale
instance (t : F) : (Q t).IsPrime := RingHom.ker_isPrime _
instance (t : F) : (P t).IsPrime := Ideal.comap_isPrime _ _
abbrev A (t : F) := Localization.AtPrime (P t)
abbrev B (t : F) := Localization.AtPrime (Q t)
noncomputable def inc (t : F) : A t →+* B t := Localization.localRingHom (P t) (Q t) scale rfl
instance (t : F) : IsLocalHom (inc t) := Localization.isLocalHom_localRingHom _ _ _ _

lemma inc_inj (t : F) : Function.Injective (inc t) := by
  exact IsLocalization.map_injective_of_injective' (S:=R) (M:=(P t).primeCompl) (Sₘ:=B t) (N := (Q t).primeCompl) (f := scale) (Rₘ := A t) (fun _ h => h) (fun h => h (Q t).zero_mem) scale_inj

lemma inc_poly (t : F) (p : R) :
    inc t (algebraMap R (A t) p) = algebraMap R (B t) (scale p) :=
  Localization.localRingHom_to_map _ _ _ _ _

lemma residue_criterion (t : F) (p q : R) :
    residue (B t) (algebraMap R (B t) p) = residue (B t) (algebraMap R (B t) q) ↔
    ev t p = ev t q := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (B t) (Q t)]
  change ev t (p-q) = 0 ↔ _
  rw [map_sub,sub_eq_zero]

lemma residue_not_surj {t : F} (ht : t ∉ Set.range (algebraMap (ZMod 2) F)) :
    ¬ Function.Surjective (ResidueField.map (inc t)) := by
  intro sur
  obtain ⟨u,hu⟩ := sur (residue (B t) (algebraMap R (B t) X))
  obtain ⟨a,rfl⟩ := residue_surjective u
  rw [ResidueField.map_residue] at hu
  obtain ⟨⟨p,s⟩,he⟩ := IsLocalization.surj (P t).primeCompl a
  have hh := congrArg (fun x => residue (B t) (inc t x)) he
  simp only [map_mul,inc_poly] at hh
  rw [hu, ← map_mul, ← map_mul] at hh
  have eh := (residue_criterion t _ _).mp hh
  rw [map_mul,show ev t X = t by simp [ev],ev_scale,ev_scale] at eh
  have hs : ev t (scale s.val) ≠ 0 := s.property
  rw [ev_scale] at hs
  apply ht
  refine ⟨(p.coeff 0 : ZMod 2) / (s.val.coeff 0 : ZMod 2), ?_⟩
  rw [map_div₀,div_eq_iff hs]
  exact eh.symm


noncomputable def fracIn (D : Type) [CommRing D] [IsDomain D] : D →+* FractionRing D :=
  algebraMap D (FractionRing D)

lemma fracIn_inj (D : Type) [CommRing D] [IsDomain D] : Function.Injective (fracIn D) :=
  IsFractionRing.injective D (FractionRing D)

lemma fracCover (D : Type) [CommRing D] [IsDomain D] (z : FractionRing D) :
    ∃ r s : D, z = fracIn D r / fracIn D s := by
  obtain ⟨r,s,_,he⟩ := IsFractionRing.div_surjective D z
  exact ⟨r,s,he.symm⟩

lemma fracOnIn {D E : Type} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]
    (f : D →+* E) (hf : Function.Injective f) (d : D) :
    onFrac f hf (fracIn D d) = fracIn E (f d) := by
  exact IsFractionRing.lift_algebraMap (g := (fracIn E).comp f) ((fracIn_inj E).comp hf) d

lemma frac_surj (t : F) : Function.Surjective (onFrac (inc t) (inc_inj t)) := by
  let φ := onFrac (inc t) (inc_inj t)
  let S := φ.fieldRange
  let j := fracIn (B t)
  let l := algebraMap R (B t)
  let m := j.comp l
  have fromA (p : R) : m (scale p) ∈ S := by
    refine ⟨fracIn (A t) (algebraMap R (A t) p),?_⟩
    change onFrac (inc t) (inc_inj t) (fracIn (A t) _) = _
    rw [fracOnIn]
    exact congrArg j (inc_poly t p)
  have integer (a : ℤ) : m (C a) ∈ S := by
    simpa [scale,coe_compRingHom_apply] using fromA (C a)
  have mi : Function.Injective m := (fracIn_inj (B t)).comp
    (FaithfulSMul.algebraMap_injective R (B t))
  have nz : m (C 2) ≠ 0 := by
    apply (map_ne_zero_iff _ mi).mpr
    norm_num
  have variable_mem : m X ∈ S := by
    have hh : m (C 2 * X) ∈ S := by simpa [scale,coe_compRingHom_apply] using fromA X
    rw [map_mul] at hh
    have hh' := S.div_mem hh (integer 2)
    rwa [mul_comm (m (C 2)), mul_div_cancel_right₀ _ nz] at hh'
  have polynomial_mem (p : R) : m p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact S.mul_mem (integer a) (S.pow_mem variable_mem n)
  have local_mem (z : B t) : j z ∈ S := by
    obtain ⟨⟨p,s⟩,he⟩ := IsLocalization.surj (Q t).primeCompl z
    have hs : m s.val ≠ 0 := (map_ne_zero_iff _ mi).mpr
      (fun ez => s.property (ez ▸ (Q t).zero_mem))
    have eq : j z * m s.val = m p := by
      simpa only [m,RingHom.comp_apply,map_mul,l] using congrArg j he
    rw [← eq_div_iff hs] at eq
    rw [eq]
    exact S.div_mem (polynomial_mem p) (polynomial_mem s.val)
  intro z
  obtain ⟨r,s,rfl⟩ := fracCover (B t) z
  exact S.div_mem (local_mem r) (local_mem s)

lemma degree_of_onto {k L : Type} [Field k] [Field L] (e : k →+* L) (sur : Function.Surjective e) :
    OMA.S_mo_354588.degree e = 1 := by
  letI := e.toAlgebra
  exact Module.rank_of_bijective_algebraMap (R:=k) (S:=L) ⟨e.injective,sur⟩

lemma surj_of_small {k L : Type} [Field k] [Field L] (e : k →+* L) (h : OMA.S_mo_354588.degree e ≤ 1) :
    Function.Surjective e := by
  letI := e.toAlgebra
  have r : Module.rank k L = 1 :=
    le_antisymm h (Cardinal.one_le_iff_pos.mpr Module.rank_pos_of_free)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp r)).2

end ResidueExample

open ResidueExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354588.main) := by
  intro universal
  obtain ⟨t,ht⟩ := outside
  letI : IsIntegrallyClosed (A t) := isIntegrallyClosed_of_isLocalization _ (P t).primeCompl (P t).primeCompl_le_nonZeroDivisors
  letI : IsIntegrallyClosed (B t) := isIntegrallyClosed_of_isLocalization _ (Q t).primeCompl (Q t).primeCompl_le_nonZeroDivisors
  have h := universal (A t) (B t) (inc t) (inc_inj t)
  rw [degree_of_onto _ (frac_surj t)] at h
  exact residue_not_surj ht (surj_of_small _ h)

