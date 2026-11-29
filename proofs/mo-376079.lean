import OMAStatements.S_mo_376079

open OMA.S_mo_376079

namespace CentralDifference

variable {p : ℕ} [Fact p.Prime]

noncomputable def grade (g : G p) : ℤ :=
  (Matrix.GeneralLinearGroup.det g).val.valuation

lemma grade_mul (g h : G p) : grade (g * h) = grade g + grade h := by
  exact (congrArg Padic.valuation (congrArg Units.val (map_mul Matrix.GeneralLinearGroup.det g h))).trans (Padic.valuation_mul (Matrix.GeneralLinearGroup.det g).ne_zero (Matrix.GeneralLinearGroup.det h).ne_zero)

lemma grade_integral (g : G p) (h : g ∈ K p) : grade g = 0 := by
  obtain ⟨A, rfl⟩ := h
  let u := Matrix.GeneralLinearGroup.det A
  have hu := PadicInt.valuation_mul u.ne_zero u⁻¹.ne_zero
  simp only [Units.mul_inv, PadicInt.valuation_one] at hu
  have hu0 : u.val.valuation = 0 := by omega
  unfold grade
  rw [Matrix.GeneralLinearGroup.map_det]
  change ((u.val : ℚ_[p])).valuation = 0
  simp [hu0]

noncomputable def degree (x : Cosets p) : ℤ :=
  Quotient.liftOn x grade fun a b hab => by
    have hz := grade_integral (a⁻¹ * b) ((QuotientGroup.leftRel_apply).mp hab)
    have h := grade_mul a (a⁻¹ * b)
    simpa [hz] using h.symm

noncomputable def primeScalar (p : ℕ) [Fact p.Prime] : G p :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

lemma degree_shift (x : Cosets p) : degree (primeScalar p • x) = degree x + 2 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change grade (primeScalar p * g) = grade g + 2
    rw [grade_mul]
    have hz : grade (primeScalar p) = 2 := by
      simp [grade, primeScalar, Matrix.GeneralLinearGroup.det_scalar, Padic.valuation_pow]
    omega

variable {k : Type*} [Field k]

lemma translate_at (g : G p) (v : Cosets p →₀ k) (x : Cosets p) :
    translate g v (g • x) = v x :=
  Finsupp.mapDomain_apply (MulAction.injective g) v x

lemma translate_mul (a b : G p) (v : Cosets p →₀ k) :
    translate a (translate b v) = translate (a*b) v := by
  ext x
  obtain ⟨x, rfl⟩ := MulAction.surjective (a*b) x
  dsimp only
  rw [translate_at, mul_smul, translate_at, translate_at]

noncomputable def diff (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] :
    (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k) :=
  translate (primeScalar p) - LinearMap.id

lemma diff_apply (v : Cosets p →₀ k) : diff p k v = translate (primeScalar p) v - v := rfl

lemma edge_values (v : Cosets p →₀ k) {a b : Cosets p}
    (ha : a ∈ v.support) (hb : b ∈ v.support)
    (lo : ∀ t ∈ v.support, degree a ≤ degree t)
    (hi : ∀ t ∈ v.support, degree t ≤ degree b) :
    a ∈ (diff p k v).support ∧ primeScalar p • b ∈ (diff p k v).support := by
  let z := primeScalar p
  have hpre : degree (z⁻¹ • a) + 2 = degree a := by
    simpa [z] using (degree_shift (z⁻¹ • a)).symm
  have prezero : v (z⁻¹ • a) = 0 := by
    by_contra hn
    have := lo _ (Finsupp.mem_support_iff.mpr hn)
    omega
  have postzero : v (z • b) = 0 := by
    by_contra hn
    have := hi _ (Finsupp.mem_support_iff.mpr hn)
    have := degree_shift b
    change degree (z • b) = degree b + 2 at this
    omega
  have htrans : translate z v a = 0 := by
    simpa [prezero] using translate_at z v (z⁻¹ • a)
  constructor
  · apply Finsupp.mem_support_iff.mpr
    change translate z v a - v a ≠ 0
    simpa [htrans] using Finsupp.mem_support_iff.mp ha
  · apply Finsupp.mem_support_iff.mpr
    change translate z v (z • b) - v (z • b) ≠ 0
    simpa [translate_at, postzero] using Finsupp.mem_support_iff.mp hb

lemma diff_ne_zero {v : Cosets p →₀ k} (hv : v ≠ 0) : diff p k v ≠ 0 := by
  have hn := Finsupp.support_nonempty_iff.mpr hv
  obtain ⟨a,ha,lo⟩ := v.support.exists_min_image degree hn
  obtain ⟨b,hb,hi⟩ := v.support.exists_max_image degree hn
  exact Finsupp.support_nonempty_iff.mp ⟨a, (edge_values v ha hb lo hi).1⟩

lemma cannot_surject {W : Submodule k (Cosets p →₀ k)} (hn : W ≠ ⊥)
    (surj : ∀ w ∈ W, ∃ v ∈ W, diff p k v = w) : False := by
  classical
  let B (n : ℕ) := ∃ w ∈ W, w ≠ 0 ∧ ∃ l : ℤ,
    ∀ x ∈ w.support, l ≤ degree x ∧ degree x ≤ l + n
  have existsB : ∃ n, B n := by
    obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hn := Finsupp.support_nonempty_iff.mpr hw0
    obtain ⟨a,ha,lo⟩ := w.support.exists_min_image degree hn
    obtain ⟨b,hb,hi⟩ := w.support.exists_max_image degree hn
    refine ⟨(degree b - degree a).toNat, w, hw, hw0, degree a, ?_⟩
    intro x hx
    have := hi x hx
    exact ⟨lo x hx, by omega⟩
  let n := Nat.find existsB
  obtain ⟨w,hw,hw0,l,hm⟩ := (Nat.find_spec existsB : B n)
  obtain ⟨v,hv,rfl⟩ := surj w hw
  have hv0 : v ≠ 0 := by rintro rfl; simp at hw0
  have hs := Finsupp.support_nonempty_iff.mpr hv0
  obtain ⟨a,ha,lo⟩ := v.support.exists_min_image degree hs
  obtain ⟨b,hb,hi⟩ := v.support.exists_max_image degree hs
  obtain ⟨h₁,h₂⟩ := edge_values v ha hb lo hi
  have e₁ := (hm a h₁).1
  have e₂ := (hm _ h₂).2
  rw [degree_shift] at e₂
  have shorter : B (degree b - degree a).toNat := by
    refine ⟨v,hv,hv0,degree a,?_⟩
    intro x hx
    have := hi x hx
    exact ⟨lo x hx, by omega⟩
  have minW : n ≤ (degree b - degree a).toNat := Nat.find_min' existsB shorter
  have := lo b hb
  omega

end CentralDifference

open CentralDifference

theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  rintro p hp k hk hc ⟨W,hW,hn,hirr⟩
  let D := diff p k
  let U := W.map D
  have hsub : U ≤ W := by
    rintro _ ⟨v,hv,rfl⟩
    exact W.sub_mem (hW _ _ hv) hv
  have hstable : stable U := by
    rintro g w ⟨v,hv,rfl⟩
    refine ⟨translate g v,hW g v hv,?_⟩
    change diff p k (translate g v) = translate g (diff p k v)
    rw [diff_apply, diff_apply, map_sub, translate_mul, translate_mul]
    rw [primeScalar, Matrix.GeneralLinearGroup.scalar_commute]
  have hne : U ≠ ⊥ := by
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hm : D v ∈ U := ⟨v,hv,rfl⟩
    intro he
    rw [he, Submodule.mem_bot] at hm
    exact diff_ne_zero hv0 hm
  have he := (hirr U hstable hsub).resolve_left hne
  apply cannot_surject hn
  intro w hw
  rwa [← he] at hw
