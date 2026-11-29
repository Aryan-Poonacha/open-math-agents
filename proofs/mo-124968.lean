import OMAStatements.S_mo_124968

open OMA.S_mo_124968 Set

private theorem build {n d : ℕ} (p : Poly n d)
    (f : Exponent n d → Poly n d →ₗ[ℚ] ℚ)
    (cf : ∀ i, Continuous (f i)) (pf : ∀ i, 0 ≤ f i p)
    (a : Poly n d) (af : ∀ i, 0 < f i a)
    (good : ∀ q, (∀ i, 0 ≤ f i q) → q ∈ nonnegative n d) :
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  let O := ⋂ i, {q : Poly n d | 0 < f i q}
  have ho : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cf i)
  have sub : O ⊆ nef n d (range f) := by
    rintro q hq _ ⟨i,rfl⟩
    exact le_of_lt (mem_iInter.mp hq i)
  refine ⟨range f,finite_range f,⟨a,interior_maximal sub ho (mem_iInter.mpr af)⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact pf i
  · intro q hq
    exact good q fun i => hq _ ⟨i,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  classical
  intro n d p hp
  let e (i : Exponent n d) : Poly n d →ₗ[ℚ] ℚ := LinearMap.proj i
  by_cases pos : ∀ i, 0 ≤ p i
  · apply build p e (fun i => continuous_apply i) pos (fun _ => 1) (fun _ => zero_lt_one)
    intro q hq x
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hq i) (Finset.prod_nonneg (fun _ _ => by positivity))
  · push Not at pos
    obtain ⟨j,hj⟩ := pos
    have nz := ne_of_lt hj
    let l : Poly n d →ₗ[ℚ] ℚ := (p j)⁻¹ • e j
    let f (i : Exponent n d) := if i=j then l else e i - (p i) • l
    have eval (q : Poly n d) : l q = (p j)⁻¹ * q j := rfl
    have lp : l p = 1 := by rw [eval,inv_mul_cancel₀ nz]
    have cont : Continuous l := (continuous_const.mul (continuous_apply j) :
      Continuous (fun q : Poly n d => (p j)⁻¹ * q j))
    let a : Poly n d := fun i => if i=j then p i else p i + 1
    have la : l a = 1 := by simp [eval,a,nz]
    refine build p f ?_ ?_ a ?_ ?_
    · intro i
      by_cases h : i=j
      · simpa [f,h] using cont
      · simp only [f,if_neg h]
        change Continuous (fun q : Poly n d => q i - p i * l q)
        exact (continuous_apply i).sub (continuous_const.mul cont)
    · intro i
      by_cases h : i=j
      · simp [f,h,lp]
      · simp [f,h,e,lp]
    · intro i
      by_cases h : i=j
      · simp [f,h,la]
      · simp [f,h,e,la,a]
    · intro q hq x
      have lpos : 0 ≤ l q := by simpa [f] using hq j
      have dom (i : Exponent n d) : l q * p i ≤ q i := by
        by_cases hi : i=j
        · subst i
          rw [eval]
          apply le_of_eq
          field_simp [nz]
        · have u := hq i
          simp only [f,if_neg hi] at u
          change 0 ≤ q i - p i * l q at u
          simpa only [mul_comm] using sub_nonneg.mp u
      let mon (i : Exponent n d) := ∏ k : Fin n, (x k : ℚ) ^ (i.val k).val
      change 0 ≤ ∑ i, q i * mon i
      calc
        0 ≤ l q * (∑ i, p i * mon i) := mul_nonneg lpos (hp x)
        _ = ∑ i, (l q * p i) * mon i := by simp [Finset.mul_sum,mul_assoc]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (dom i)
          (Finset.prod_nonneg fun _ _ => by positivity)
