import OMAStatements.S_mo_191964

open Finset

/-- A feasible pair has a nonnegative first coordinate. -/
theorem mo191964_lb (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow0 : ∀ i, 0 ≤ ∑ j, M i j)
    (t : ℝ) (x : Fin n → ℝ) (hx1 : ∀ i, x i ≤ 1) (j : Fin n) (hj : x j = 1)
    (hfe : ∑ k, M j k * x k ≤ t * x j) : 0 ≤ t := by
  have h1 : ∑ k, M j k ≤ ∑ k, M j k * x k := by
    refine sum_le_sum (fun k _ => ?_)
    by_cases hk : k = j
    · rw [hk, hj, mul_one]
    · have := mul_le_mul_of_nonpos_left (hx1 k) (hoff j k (fun h => hk h.symm))
      linarith
  rw [hj, mul_one] at hfe
  linarith [hrow0 j]

/-- A real matrix with nonpositive off-diagonal entries and row sums in `[0, 1]` has a real
eigenvalue in `[0, 1]`. -/
theorem mo191964_core (n : ℕ) (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hrow0 : ∀ i, 0 ≤ ∑ j, M i j)
    (hrow1 : ∀ i, ∑ j, M i j ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t • (1 : Matrix (Fin n) (Fin n) ℝ) - M).det = 0 := by
  obtain ⟨S, hSdef⟩ : ∃ S : Set (ℝ × (Fin n → ℝ)), S =
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) ∩
        (⋃ j : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 j = 1})) ∩
        ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | ∑ k, M i k * p.2 k ≤ p.1 * p.2 i} := ⟨_, rfl⟩
  have hmem : ∀ p : ℝ × (Fin n → ℝ), p ∈ S ↔
      ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧ (∃ j, p.2 j = 1) ∧
        ∀ i, ∑ k, M i k * p.2 k ≤ p.1 * p.2 i := by
    intro p
    rw [hSdef]
    simp [and_assoc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      exact ⟨h1, h3, fun i => ⟨h2 i, h4 i⟩, h5⟩
    · rintro ⟨h1, h3, h, h5⟩
      exact ⟨⟨h1, fun i => (h i).1⟩, ⟨h3, fun i => (h i).2⟩, h5⟩
  have hclosed : IsClosed S := by
    rw [hSdef]
    refine ((isClosed_Icc.prod (isClosed_set_pi (fun _ _ => isClosed_Icc))).inter
      (isClosed_iUnion_of_finite (fun j => isClosed_eq (by fun_prop) continuous_const))).inter
      (isClosed_iInter (fun i => isClosed_le (by fun_prop) (by fun_prop)))
  have hcompact : IsCompact S := by
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
    refine hK.of_isClosed_subset hclosed ?_
    rw [hSdef]
    exact fun p hp => hp.1.1
  have hne : S.Nonempty := by
    refine ⟨(1, fun _ => 1), (hmem _).mpr ⟨⟨⟨by norm_num, le_rfl⟩, fun _ => ⟨by norm_num, le_rfl⟩⟩,
      ⟨⟨0, hn⟩, rfl⟩, fun i => ?_⟩⟩
    simpa using hrow1 i
  obtain ⟨⟨t, x⟩, hpS, hmin⟩ := hcompact.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨⟨⟨ht0, ht1⟩, hx⟩, ⟨j, hj⟩, hfe⟩ := (hmem _).mp hpS
  simp only at ht0 ht1 hx hj hfe
  refine ⟨t, ht0, ht1, ?_⟩
  by_contra hdet
  -- solve (t - M) y = 1
  obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℝ,
      y = (t • (1 : Matrix (Fin n) (Fin n) ℝ) - M)⁻¹.mulVec (fun _ => 1) := ⟨_, rfl⟩
  have hNy : (t • (1 : Matrix (Fin n) (Fin n) ℝ) - M).mulVec y = fun _ => 1 := by
    rw [hydef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hy : ∀ i, t * y i - ∑ k, M i k * y k = 1 := by
    intro i
    have h := congrFun hNy i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨u, hudef⟩ : ∃ u : Fin n → ℝ, ∀ i, u i = y i + (|y j| + 1) * x i := ⟨_, fun _ => rfl⟩
  have hc0 : 0 < |y j| + 1 := by positivity
  have hMu : ∀ i, ∑ k, M i k * u k ≤ t * u i - 1 := by
    intro i
    have e1 : ∑ k, M i k * u k = ∑ k, M i k * y k + (|y j| + 1) * ∑ k, M i k * x k := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun k _ => by rw [hudef]; ring)
    have h1 := mul_le_mul_of_nonneg_left (hfe i) hc0.le
    rw [e1, hudef]
    linarith [hy i]
  obtain ⟨v, hvdef⟩ : ∃ v : Fin n → ℝ, ∀ i, v i = max (u i) 0 := ⟨_, fun _ => rfl⟩
  have hv0 : ∀ i, 0 ≤ v i := fun i => by rw [hvdef]; exact le_max_right _ _
  have hvu : ∀ i, u i ≤ v i := fun i => by rw [hvdef]; exact le_max_left _ _
  obtain ⟨j', -, hj'⟩ := exists_max_image (univ : Finset (Fin n)) v ⟨j, mem_univ j⟩
  have hm1 : 1 ≤ v j' := by
    have h1 : u j = y j + (|y j| + 1) := by rw [hudef, hj, mul_one]
    have h2 := hvu j
    have h3 := hj' j (mem_univ j)
    linarith [neg_abs_le (y j)]
  have hm0 : 0 < v j' := by linarith
  have hMv : ∀ i, ∑ k, M i k * v k ≤ (t - 1 / v j') * v i := by
    intro i
    by_cases hui : 0 < u i
    · have hvi : v i = u i := by rw [hvdef]; exact max_eq_left hui.le
      have h1 : ∑ k, M i k * v k ≤ ∑ k, M i k * u k := by
        refine sum_le_sum (fun k _ => ?_)
        by_cases hk : k = i
        · rw [hk, hvi]
        · exact mul_le_mul_of_nonpos_left (hvu k) (hoff i k (fun h => hk h.symm))
      have h2 := hMu i
      have h3 : v i / v j' ≤ 1 := (div_le_one hm0).mpr (hj' i (mem_univ i))
      have h4 : (t - 1 / v j') * v i = t * v i - v i / v j' := by ring
      rw [h4, hvi] at *
      linarith
    · have hvi : v i = 0 := by rw [hvdef]; exact max_eq_right (not_lt.mp hui)
      have h1 : ∑ k, M i k * v k ≤ 0 := by
        refine sum_nonpos (fun k _ => ?_)
        by_cases hk : k = i
        · rw [hk, hvi, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k (fun h => hk h.symm)) (hv0 k)
      rw [hvi, mul_zero]
      exact h1
  -- the improved feasible pair
  have hfe' : ∀ i, ∑ k, M i k * (v k / v j') ≤ (t - 1 / v j') * (v i / v j') := by
    intro i
    have e1 : ∑ k, M i k * (v k / v j') = (∑ k, M i k * v k) / v j' := by
      rw [sum_div]
      exact sum_congr rfl (fun k _ => by ring)
    rw [e1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hMv i) hm0.le
  have hx01 : ∀ i, 0 ≤ v i / v j' ∧ v i / v j' ≤ 1 := fun i =>
    ⟨div_nonneg (hv0 i) hm0.le, (div_le_one hm0).mpr (hj' i (mem_univ i))⟩
  have hjj : v j' / v j' = 1 := div_self hm0.ne'
  have ht'0 : 0 ≤ t - 1 / v j' :=
    mo191964_lb n M hoff hrow0 (t - 1 / v j') (fun i => v i / v j') (fun i => (hx01 i).2) j' hjj
      (hfe' j')
  have hpos : 0 < 1 / v j' := by positivity
  have hmem' : ((t - 1 / v j', fun i => v i / v j') : ℝ × (Fin n → ℝ)) ∈ S :=
    (hmem _).mpr ⟨⟨⟨ht'0, by linarith⟩, hx01⟩, ⟨j', hjj⟩, hfe'⟩
  have hle : t ≤ t - 1 / v j' := hmin hmem'
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_191964.main := by
  intro n A hA e he hne M hM hdet
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (funext (fun i => Fin.elim0 i)) hne
    · exact h
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => by
    rcases hA i j with h | h <;> simp [h]
  have he0 : ∀ i, 0 ≤ e i ∧ e i ≤ 1 := fun i => by
    rcases he i with h | h <;> simp [h]
  have hfin : ∀ t : ℝ, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - M).det = 0 →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ M.mulVec v = t • v := by
    intro t ht
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  rcases hM with hM | hM
  · -- out-degree Laplacian: row sums of M are e
    have hoff : ∀ i j, i ≠ j → M i j ≤ 0 := by
      intro i j hij
      rw [hM]
      simp [hij]
      exact hA0 i j
    have hrow : ∀ i, ∑ j, M i j = e i := by
      intro i
      rw [hM]
      simp [Matrix.diagonal_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    obtain ⟨t, ht0, ht1, htdet⟩ := mo191964_core n hn M hoff
      (fun i => by rw [hrow]; exact (he0 i).1) (fun i => by rw [hrow]; exact (he0 i).2)
    exact ⟨t, ht0, ht1, hfin t htdet⟩
  · -- in-degree Laplacian: column sums of M are e, so use the transpose
    have hoff : ∀ i j, i ≠ j → M.transpose i j ≤ 0 := by
      intro i j hij
      rw [hM]
      simp [Ne.symm hij]
      exact hA0 j i
    have hrow : ∀ i, ∑ j, M.transpose i j = e i := by
      intro i
      rw [hM]
      simp [Matrix.diagonal_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    obtain ⟨t, ht0, ht1, htdet⟩ := mo191964_core n hn M.transpose hoff
      (fun i => by rw [hrow]; exact (he0 i).1) (fun i => by rw [hrow]; exact (he0 i).2)
    have htdet' : (t • (1 : Matrix (Fin n) (Fin n) ℝ) - M).det = 0 := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one]
      exact htdet
    exact ⟨t, ht0, ht1, hfin t htdet'⟩
