import OMAStatements.S_mo_99407

/-
Lior Bary-Soroker's answer of 2012-06-13, following a discussion with
Aaron Silberstein, supplies the Artin–Schreier family and the argument.
Only the Lean formalization is this submission's own.
-/
namespace OMA.LaurentGalois

open HahnSeries IntermediateField
open scoped IntermediateField

private def exponent (p n : ℕ) : ℤ := -(p : ℤ) * n - 1

private noncomputable def pole (K : Type*) [Field K] (p n : ℕ) : LaurentSeries K :=
  single (exponent p n) 1

private lemma pole_order (K : Type*) [Field K] (p n : ℕ) :
    (pole K p n).orderTop = (exponent p n : WithTop ℤ) := orderTop_single one_ne_zero

private lemma no_pole (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime]
    (x : LaurentSeries K) (n : ℕ) : (x^p-x).orderTop ≠ (exponent p n : WithTop ℤ) := by
  intro h
  have hp' := hp.out.one_lt
  have hpz : (1 : ℤ) < p := by exact_mod_cast hp'
  have hn : exponent p n < 0 := by unfold exponent; nlinarith [Nat.cast_nonneg (α := ℤ) n]
  by_cases hx : x = 0
  · subst x
    simp [zero_pow hp.out.ne_zero] at h
  have ho : x.orderTop = (x.order : WithTop ℤ) := (order_eq_orderTop_of_ne_zero hx).symm
  have hpow : (x^p).orderTop = ((p : ℤ) * x.order : ℤ) := by
    rw [← order_eq_orderTop_of_ne_zero (pow_ne_zero p hx),order_pow,nsmul_eq_mul]
  by_cases hneg : x.order < 0
  · have hlt : (x^p).orderTop < x.orderTop := by
      rw [ho,hpow,WithTop.coe_lt_coe]
      nlinarith
    rw [orderTop_sub hlt,hpow,WithTop.coe_eq_coe] at h
    have hd : (p : ℤ) ∣ 1 := ⟨-(x.order + n),by unfold exponent at h; nlinarith⟩
    exact (not_le_of_gt hpz) (Int.le_of_dvd zero_lt_one hd)
  · have hb := min_orderTop_le_orderTop_sub (x := x^p) (y := x)
    rw [h,ho,hpow,← WithTop.coe_min,WithTop.coe_le_coe] at hb
    exact (not_lt_of_ge ((le_min (mul_nonneg (by positivity) (le_of_not_gt hneg)) (le_of_not_gt hneg)).trans hb)) hn

private lemma pole_diff_order (K : Type*) [Field K] {p i j : ℕ} [hp : Fact p.Prime] (h : i < j) :
    (pole K p j - pole K p i).orderTop = (exponent p j : WithTop ℤ) := by
  rw [orderTop_sub, pole_order]
  rw [pole_order,pole_order,WithTop.coe_lt_coe]
  have hij : (i : ℤ) < j := by exact_mod_cast h
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  unfold exponent
  nlinarith

section Characters
variable {F A : Type*} [Field F] [Field A] [Algebra F A]
variable (p : ℕ) [hp : Fact p.Prime] [hchar : CharP A p]

private abbrev Values (A : Type*) [Field A] := Multiplicative (⊥ : Subfield A)

include hp hchar in
private lemma prime_fixed (σ : A ≃ₐ[F] A) (z : A) (h : z ∈ (⊥ : Subfield A)) : σ z = z := by
  obtain ⟨i,rfl⟩ := (mem_bot_iff_intCast p A).mp h
  exact map_intCast _ _

private lemma translation_mem (x : A) {a : F} (hx : x^p-x = algebraMap F A a) (σ : A ≃ₐ[F] A) :
    σ x - x ∈ (⊥ : Subfield A) := by
  apply (Subfield.mem_bot_iff_pow_eq_self A p).mpr
  rw [sub_pow_char]
  have h : (σ x)^p - σ x = algebraMap F A a := by
    rw [← map_pow, ← map_sub, hx, σ.commutes]
  linear_combination h - hx

private noncomputable def character (x : A) {a : F} (hx : x^p-x = algebraMap F A a) :
    (A ≃ₐ[F] A) →* Values A where
  toFun σ := Multiplicative.ofAdd ⟨σ x - x,translation_mem p x hx σ⟩
  map_one' := by apply congrArg Multiplicative.ofAdd; apply Subtype.ext; exact sub_self _
  map_mul' σ τ := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    change σ (τ x) - x = (σ x - x) + (τ x - x)
    have h := prime_fixed p σ (τ x - x) (translation_mem p x hx τ)
    rw [map_sub] at h
    linear_combination h

private lemma fixed_simple (x : A) (σ : A ≃ₐ[F] A) :
    σ ∈ (F⟮x⟯).fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h => h x (mem_adjoin_simple_self _ _)
  · intro h y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => obtain rfl : z = x := hz; exact h
    | algebraMap z => exact σ.commutes z
    | add z w _ _ hz hw => simp [hz,hw]
    | mul z w _ _ hz hw => simp [hz,hw]
    | inv z _ hz => simp [hz]

private lemma char_ker (x : A) {a : F} (hx : x^p-x = algebraMap F A a) :
    (character p x hx).ker = (F⟮x⟯).fixingSubgroup := by
  ext σ
  rw [fixed_simple, MonoidHom.mem_ker]
  change Multiplicative.ofAdd (⟨σ x-x,_⟩ : (⊥ : Subfield A)) = Multiplicative.ofAdd 0 ↔ _
  exact Multiplicative.ofAdd.injective.eq_iff.trans (Subtype.ext_iff.trans sub_eq_zero)

private lemma char_galois [IsGalois F A] (x : A) {a : F} (hx : x^p-x = algebraMap F A a) :
    IsGalois F (F⟮x⟯) :=
  (InfiniteGalois.normal_iff_isGalois _).mp ((char_ker p x hx) ▸ inferInstanceAs (character p x hx).ker.Normal)

private lemma val_card : Nat.card (Values A) = p := Subfield.card_bot A p

private lemma char_surj [IsGalois F A] (x : A) {a : F} (hx : x^p-x = algebraMap F A a)
    (hbase : x ∉ Set.range (algebraMap F A)) : Function.Surjective (character p x hx) := by
  let χ := character p x hx
  let := Subfield.fintypeBot A p
  have hdiv : Nat.card χ.range ∣ p := val_card (A := A) p ▸ χ.range.card_subgroup_dvd_card
  rcases (Nat.dvd_prime hp.out).mp hdiv with hone | hall
  · have hs := Nat.card_eq_one_iff_unique.mp hone
    have : Subsingleton χ.range := hs.1
    exfalso
    apply hbase
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro σ
    apply (fixed_simple x σ).mp
    rw [← char_ker p x hx]
    change χ σ = 1
    exact congrArg Subtype.val (Subsingleton.elim (χ.rangeRestrict σ) 1)
  · apply MonoidHom.range_eq_top.mp
    apply Subgroup.eq_top_of_card_eq
    exact hall.trans (val_card (A := A) p).symm

private lemma simple_degree [IsGalois F A] (x : A) {a : F} (hx : x^p-x = algebraMap F A a)
    (hbase : x ∉ Set.range (algebraMap F A)) : Module.finrank F (F⟮x⟯) = p := by
  let E := F⟮x⟯
  let : IsGalois F E := char_galois p x hx
  let : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let χ := character p x hx
  let ρ := AlgEquiv.restrictNormalHom (F := F) (K₁ := A) E
  have hker : ρ.ker = χ.ker := E.restrictNormalHom_ker.trans (char_ker p x hx).symm
  let eqv := (QuotientGroup.quotientKerEquivOfSurjective ρ
    (AlgEquiv.restrictNormalHom_surjective A)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective χ (char_surj p x hx hbase)))
  change Module.finrank F E = p
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr eqv.toEquiv).trans (val_card (A := A) p)

end Characters

section Counting
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [IsGalois F A]
variable (p : ℕ) [hp : Fact p.Prime] [CharP A p]

private lemma factor_fun {G H Q : Type*} [Group G] [Group H] [Group Q]
    (χ : G →* Q) (ρ : G →* H) (hρ : Function.Surjective ρ) (hle : ρ.ker ≤ χ.ker) :
    ∃ q : H → Q, ∀ σ, q (ρ σ) = χ σ := by
  refine ⟨fun a => χ (hρ a).choose,fun σ => ?_⟩
  have hk : (hρ (ρ σ)).choose / σ ∈ ρ.ker := by
    simp [MonoidHom.mem_ker,(hρ (ρ σ)).choose_spec]
  simpa only [MonoidHom.mem_ker,map_div,div_eq_one] using hle hk

private lemma infinite_fields (a : ℕ → F) (x : ℕ → A)
    (hx : ∀ n, x n ^ p - x n = algebraMap F A (a n))
    (hout : ∀ n, x n ∉ Set.range (algebraMap F A))
    (hinj : Function.Injective fun n => character p (x n) (hx n)) :
    Infinite {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p} := by
  classical
  let Fields := {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p}
  let (E : Fields) : IsGalois F E.val := E.property.1
  let (E : Fields) : FiniteDimensional F E.val := Module.finite_of_finrank_pos (E.property.2.symm ▸ hp.out.pos)
  let ρ (E : Fields) : (A ≃ₐ[F] A) →* (E.val ≃ₐ[F] E.val) := AlgEquiv.restrictNormalHom E.val
  let L (n : ℕ) : Fields := ⟨F⟮x n⟯,char_galois p _ (hx n),simple_degree p _ (hx n) (hout n)⟩
  let χ (n : ℕ) := character p (x n) (hx n)
  have fac (n : ℕ) : ∃ q : ((L n).val ≃ₐ[F] (L n).val) → Values A, ∀ σ, q (ρ (L n) σ) = χ n σ :=
    factor_fun (χ n) (ρ (L n)) (AlgEquiv.restrictNormalHom_surjective A)
      (((L n).val.restrictNormalHom_ker).trans (char_ker p _ (hx n)).symm).le
  let Tag := (E : Fields) × ((E.val ≃ₐ[F] E.val) → Values A)
  let tag (n : ℕ) : Tag := ⟨L n,(fac n).choose⟩
  let readTag (b : Tag) (σ : A ≃ₐ[F] A) : Values A := b.2 (ρ b.1 σ)
  by_contra h
  have : Finite Fields := not_infinite_iff_finite.mp h
  let := Subfield.fintypeBot A p
  obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite tag
  apply hij
  apply hinj
  apply MonoidHom.ext
  intro σ
  exact ((fac i).choose_spec σ).symm.trans ((congrArg (fun b => readTag b σ) eq).trans ((fac j).choose_spec σ))

private lemma not_dense_gen (a : ℕ → F) (x : ℕ → A)
    (hx : ∀ n, x n ^ p - x n = algebraMap F A (a n))
    (hdiff : ∀ i j, i < j → x j - x i ∉ Set.range (algebraMap F A)) :
    ¬ ∃ S : Finset (A ≃ₐ[F] A), Dense (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) := by
  classical
  rintro ⟨S,hS⟩
  let := Subfield.fintypeBot A p
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n (σ : S) => character p (x n) (hx n) σ.val)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  let z := x j - x i
  let E := F⟮z⟯
  have hsub : (S : Set (A ≃ₐ[F] A)) ⊆ E.fixingSubgroup := by
    intro σ hσ
    apply (fixed_simple z σ).mpr
    have h := congrArg (fun c : Values A => (Multiplicative.toAdd c : (⊥ : Subfield A)).val) (congrFun heq ⟨σ,hσ⟩)
    change σ (x i) - x i = σ (x j) - x j at h
    change σ (x j - x i) = x j - x i
    rw [map_sub]
    linear_combination -h
  have hc : (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) ⊆ E.fixingSubgroup := (Subgroup.closure_le _).mpr hsub
  apply hdiff i j hlt
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr
  intro σ
  exact (fixed_simple z σ).mp ((closure_minimal hc (InfiniteGalois.fixingSubgroup_isClosed E)) (hS σ))

end Counting

private lemma result (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    let F := LaurentSeries K
    let A := SeparableClosure F
    Infinite {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p} ∧
      ¬ ∃ S : Finset (A ≃ₐ[F] A), Dense (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) := by
  classical
  let F := LaurentSeries K
  let A := SeparableClosure F
  let : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
  let a : ℕ → F := pole K p
  have roots (n : ℕ) : ∃ z : A, z^p-z = algebraMap F A (a n) := by
    obtain ⟨z,hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
      p p (1 : A) (-1) (-(algebraMap F A (a n))) dvd_rfl hp.out.two_le (neg_ne_zero.mpr one_ne_zero)
    exact ⟨z,by linear_combination hz⟩
  choose x hx using roots
  have hout (n : ℕ) : x n ∉ Set.range (algebraMap F A) := by
    rintro ⟨y,hy⟩
    have h : y^p-y = a n := (algebraMap F A).injective (by rw [map_sub,map_pow,hy,hx])
    exact no_pole K p y n ((congrArg HahnSeries.orderTop h).trans (pole_order K p n))
  have hdiff (i j : ℕ) (hij : i < j) : x j - x i ∉ Set.range (algebraMap F A) := by
    rintro ⟨y,hy⟩
    have h : y^p-y = a j-a i := by
      apply (algebraMap F A).injective
      rw [map_sub,map_pow,hy,sub_pow_char,map_sub,← hx,← hx]
      ring
    exact no_pole K p y j ((congrArg HahnSeries.orderTop h).trans (pole_diff_order K hij))
  refine ⟨infinite_fields p a x hx hout ?_,not_dense_gen p a x hx hdiff⟩
  intro i j eq
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact @this j i eq.symm (Ne.symm hne) (by omega)
  apply hdiff i j hlt
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have h := congrArg (fun c : Values A => (Multiplicative.toAdd c : (⊥ : Subfield A)).val) (DFunLike.congr_fun eq σ)
  change σ (x i) - x i = σ (x j) - x j at h
  rw [map_sub]
  linear_combination -h

end OMA.LaurentGalois

open OMA.LaurentGalois in
theorem OMA.solution : type_of% @OMA.S_mo_99407.main := result
