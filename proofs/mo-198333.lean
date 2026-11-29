import OMAStatements.S_mo_198333

open OMA.S_mo_198333 MvPolynomial

namespace WeightedExample

abbrev P := Poly 2
abbrev D := Fin 2 →₀ ℕ
def w : Fin 2 → ℕ := ![2,3]
noncomputable abbrev x : P := X 0
noncomputable abbrev y : P := X 1
noncomputable abbrev f : Fin 2 → P := ![x*y,x^3+y^2]
noncomputable abbrev I : Ideal P := Ideal.span (Set.range f)
noncomputable abbrev m (p : P) := Ideal.Quotient.mk I p

theorem wt (d : D) : Finsupp.weight w d = 2 * d 0 + 3 * d 1 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_two, w, mul_comm]

theorem homogeneous : ∀ i, ∃ d, IsWeightedHomogeneous w (f i) d := by
  intro i
  have hx := isWeightedHomogeneous_X (R := ℂ) w (0 : Fin 2)
  have hy := isWeightedHomogeneous_X (R := ℂ) w (1 : Fin 2)
  fin_cases i
  · exact ⟨5, hx.mul hy⟩
  · exact ⟨6, (hx.pow 3).add (hy.pow 2)⟩

-- This ideal consists of polynomials supported in weights at least k.
noncomputable def high (k : ℕ) : Ideal P :=
  Ideal.span ((fun d : D => monomial d (1 : ℂ)) '' {d | k ≤ Finsupp.weight w d})

theorem high_iff {k : ℕ} {p : P} :
    p ∈ high k ↔ ∀ d ∈ p.support, k ≤ Finsupp.weight w d := by
  rw [high, mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    obtain ⟨a,ha,hle⟩ := h d hd
    change k ≤ Finsupp.weight w a at ha
    have h0 := hle 0
    have h1 := hle 1
    rw [wt] at ha ⊢
    omega
  · exact fun h d hd => ⟨d,h d hd,le_rfl⟩

theorem initial_high : I ≤ high 5 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply high_iff.mpr
  intro d hd
  have hx := isWeightedHomogeneous_X (R := ℂ) w (0 : Fin 2)
  have hy := isWeightedHomogeneous_X (R := ℂ) w (1 : Fin 2)
  fin_cases i
  · exact le_of_eq ((hx.mul hy) (mem_support_iff.mp hd)).symm
  · have h : IsWeightedHomogeneous w (x^3+y^2) 6 := (hx.pow 3).add (hy.pow 2)
    exact (by decide : 5 ≤ 6).trans (le_of_eq (h (mem_support_iff.mp hd)).symm)

theorem low_coeff {p : P} (hp : p ∈ I) {d : D} (hd : Finsupp.weight w d < 5) :
    coeff d p = 0 := by
  by_contra hn
  exact (Nat.not_le.mpr hd) ((high_iff.mp (initial_high hp)) d (mem_support_iff.mpr hn))

theorem first_mem : x*y ∈ I := Ideal.subset_span ⟨0,rfl⟩
theorem second_mem : x^3+y^2 ∈ I := Ideal.subset_span ⟨1,rfl⟩

theorem proper : I ≠ ⊤ := by
  intro hi
  have h : (1:P) ∈ I := hi ▸ Submodule.mem_top
  have hz := low_coeff h (d:=0) (by simp)
  simp at hz

theorem low_unique {j : Fin 2} {p : P} (h : IsWeightedHomogeneous w p (w j)) :
    p = C (coeff (Finsupp.single j 1) p) * X j := by
  rw [show C (coeff (Finsupp.single j 1) p) * X j =
    monomial (Finsupp.single j 1) (coeff (Finsupp.single j 1) p) by
      change C _ * monomial _ 1 = _
      rw [C_mul_monomial, mul_one]]
  apply h.eq_monomial_of_unique_weight
  intro d hd
  rw [wt] at hd
  ext i
  fin_cases j <;> fin_cases i <;> simp [w] at hd ⊢ <;> omega


open scoped Pointwise

theorem regular_seq : RingTheory.Sequence.IsRegular P (List.ofFn f) := by
  classical
  have hxy : ¬ x ∣ y := by simp
  have hyx : ¬ y ∣ x := by simp
  have hxg : ¬ x ∣ x^3+y^2 := fun h =>
    hxy (X_prime.dvd_of_dvd_pow ((dvd_add_right (dvd_pow_self x (by decide : 3 ≠ 0))).mp h))
  have hyg : ¬ y ∣ x^3+y^2 := fun h =>
    hyx (X_prime.dvd_of_dvd_pow ((dvd_add_left (dvd_pow_self y (by decide : 2 ≠ 0))).mp h))
  rw [RingTheory.Sequence.isRegular_iff]
  constructor
  · change RingTheory.Sequence.IsWeaklyRegular P [x*y,x^3+y^2]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨IsSMulRegular.of_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)), ?_⟩
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro p hp
    have mem (z : P) : z ∈ (x*y) • (⊤ : Submodule P P) ↔ x*y ∣ z := by
      rw [Submodule.mem_smul_pointwise_iff_exists]
      simp [dvd_def, eq_comm]
    apply (mem p).mpr
    have h := (mem _).mp hp
    change x*y ∣ (x^3+y^2)*p at h
    have hx : x ∣ p := (X_prime.dvd_mul.mp ((dvd_mul_right x y).trans h)).resolve_left hxg
    have hy : y ∣ p := (X_prime.dvd_mul.mp ((dvd_mul_left y x).trans h)).resolve_left hyg
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,hv⟩ := (X_prime.dvd_mul.mp hy).resolve_left hyx
    exact ⟨v,by rw [hv, mul_assoc]⟩
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    apply Ne.symm
    convert proper using 1
    apply congrArg Ideal.span
    ext p
    simp [or_comm]

theorem artinian : IsArtinianRing (P ⧸ I) := by
  have hxy : m x * m y = 0 := by
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr first_mem
  have hrel : m x ^ 3 + m y ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr second_mem
  have hx : m x ^ 4 = 0 := by linear_combination (m x)*hrel - (m y)*hxy
  have hy : m y ^ 3 = 0 := by linear_combination (m y)*hrel - (m x)^2*hxy
  have integralX : ∀ i : Fin 2, IsIntegral ℂ (m (X i)) := by
    intro i
    fin_cases i
    · refine ⟨Polynomial.X^4, Polynomial.monic_X.pow _, ?_⟩
      simpa using hx
    · refine ⟨Polynomial.X^3, Polynomial.monic_X.pow _, ?_⟩
      simpa using hy
  let : Algebra.IsIntegral ℂ (P ⧸ I) := ⟨by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) a
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap (R:=ℂ) (A:=P ⧸ I) (x:=c)
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa only [map_mul] using hp.mul (integralX i)⟩
  let : Module.Finite ℂ (P ⧸ I) := Algebra.IsIntegral.finite
  exact IsArtinianRing.of_finite ℂ _


noncomputable def scale (c : Fin 2 → ℂ) : P →ₐ[ℂ] P := aeval fun i => C (c i) * X i

theorem scale_mono (c : Fin 2 → ℂ) (e : D) (a : ℂ) :
    scale c (monomial e a) = monomial e (a * ((c 0)^(e 0) * (c 1)^(e 1))) := by
  rw [scale, aeval_monomial, monomial_eq, Finsupp.prod_fintype, Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_two, algebraMap_eq, mul_pow, map_mul, map_pow]
    ring
  all_goals simp

theorem scale_coeff (c : Fin 2 → ℂ) (d : D) (p : P) :
    coeff d (scale c p) = coeff d p * (c 0 ^ d 0 * c 1 ^ d 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [scale_mono]
    by_cases he : e = d <;> simp [coeff_monomial, *]
  | add a b ha hb =>
    simp only [map_add, coeff_add, ha, hb, add_mul]

-- The only monomials of weights 2 and 3 are x and y respectively.
theorem diagonal (φ : P →ₐ[ℂ] (P ⧸ I))
    (hg : ∀ j, ∃ p : P, IsWeightedHomogeneous w p (w j) ∧ φ (X j) = m p) :
    ∃ c : Fin 2 → ℂ, φ = (Ideal.Quotient.mkₐ ℂ I).comp (scale c) := by
  choose p hp hφ using hg
  let c := fun j => coeff (Finsupp.single j 1) (p j)
  refine ⟨c, MvPolynomial.algHom_ext fun j => ?_⟩
  rw [hφ, low_unique (hp j)]
  simp [scale,c]

theorem nonzero_scales (c : Fin 2 → ℂ)
    (hs : Function.Surjective ((Ideal.Quotient.mkₐ ℂ I).comp (scale c))) : ∀ j, c j ≠ 0 := by
  intro j hj
  obtain ⟨p,hp⟩ := hs (m (X j))
  change m (scale c p) = m (X j) at hp
  have hw : Finsupp.weight w (Finsupp.single j 1) < 5 := by
    rw [Finsupp.weight_single]; fin_cases j <;> decide
  have h := low_coeff (Ideal.Quotient.eq.mp hp) hw
  rw [coeff_sub, scale_coeff, coeff_X, if_pos rfl] at h
  fin_cases j <;> simp_all

theorem kernel_high {c : Fin 2 → ℂ} (hn : ∀ j, c j ≠ 0) {p : P}
    (hp : m (scale c p) = 0) : p ∈ high 5 := by
  apply high_iff.mpr
  intro d hd
  by_contra! h
  have hz := low_coeff (Ideal.Quotient.eq_zero_iff_mem.mp hp) h
  rw [scale_coeff] at hz
  exact (mul_ne_zero (mem_support_iff.mp hd)
    (mul_ne_zero (pow_ne_zero _ (hn 0)) (pow_ne_zero _ (hn 1)))) hz


-- A monic relation retains its pure power; that power cannot have weight five.
theorem monic_high {p : P} (hp : p ∈ high 5) {d : ℕ} (hd : IsWeightedHomogeneous w p d)
    {j : Fin 2} {k : ℕ} {r : P} (hpr : p = X j ^ k + r) (hr : ∀ a ∈ r.support, a j < k) :
    p ∈ high 6 := by
  let e := Finsupp.single j k
  have h0 : coeff e r = 0 := by
    by_contra h
    simpa [e] using hr e (mem_support_iff.mpr h)
  have h1 : coeff e p ≠ 0 := by
    rw [hpr, coeff_add, h0, add_zero, coeff_X_pow, if_pos rfl]
    exact one_ne_zero
  have h5 := high_iff.mp hp e (mem_support_iff.mpr h1)
  have he := hd h1
  change Finsupp.weight w (Finsupp.single j k) = d at he
  rw [Finsupp.weight_single] at he
  have hne : d ≠ 5 := by
    fin_cases j <;> simp [w, nsmul_eq_mul] at he <;> omega
  rw [hd h1] at h5
  exact high_iff.mpr fun a ha => by rw [hd (mem_support_iff.mp ha)]; omega

theorem mixed_low : x*y ∉ high 6 := by
  let d : D := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm : x*y = monomial d (1:ℂ) := by
    change monomial _ 1 * monomial _ 1 = _
    rw [monomial_mul, one_mul]
  intro h
  have ha : d ∈ (x*y).support := mem_support_iff.mpr (by rw [hm]; simp [coeff_monomial])
  have hk := high_iff.mp h d ha
  have hw : Finsupp.weight w d = 5 := by simp [d,Finsupp.weight_single,w]
  omega

theorem obstruction : ¬ Presentation w I := by
  rintro ⟨φ, g, hs, hg, hker, hmon⟩
  obtain ⟨c,rfl⟩ := diagonal φ hg
  have hn := nonzero_scales c hs
  have hspan : Ideal.span (Set.range g) ≤ high 6 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i,rfl⟩
    rw [← hker] at hi
    obtain ⟨⟨d,hd⟩, j,k,r,hpr,hr⟩ := hmon i
    exact monic_high (kernel_high hn hi) hd hpr hr
  apply mixed_low
  apply hspan
  rw [← hker]
  change m (scale c (x*y)) = 0
  have he : scale c (x*y) = (C (c 0) * C (c 1)) * (x*y) := by
    simp [scale,x,y]
    ring
  rw [he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ first_mem)

end WeightedExample
theorem OMA.solution : type_of% @OMA.S_mo_198333.main := by
  intro h
  exact WeightedExample.obstruction
    (h 2 WeightedExample.w WeightedExample.f (by decide) WeightedExample.homogeneous
      WeightedExample.regular_seq WeightedExample.artinian)
