import OMAStatements.S_mo_416732

open OMA.S_mo_416732

theorem OMA.ind_sum (m t : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ j : Fin m, (if j.val = t then c else 0) ≤ c := by
  by_cases h : t < m
  · rw [Finset.sum_eq_single (⟨t, h⟩ : Fin m)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_zero]
    · exact hc
    · intro j _
      rw [if_neg]
      have := j.isLt
      omega

theorem OMA.w_le (m : ℕ) (a : ℝ) (ha : 0 < a) (i j : Fin m) :
    ‖edgeWeight a i j‖ ≤ (if j.val = i.val + 1 then 1 else 0) + (if j.val = i.val - 1 then 1 else 0)
      + (if j.val = i.val + 2 then a else 0) + (if j.val = i.val - 2 then a else 0) := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  unfold edgeWeight
  split_ifs <;> simp only [norm_one, norm_zero, hna] <;> first | linarith | (exfalso; omega)

theorem OMA.row_le (m : ℕ) (a : ℝ) (ha : 0 < a) (i : Fin m) :
    ∑ j : Fin m, ‖edgeWeight a i j‖ ≤ 2 + 2 * a := by
  refine le_trans (Finset.sum_le_sum (fun j _ => OMA.w_le m a ha i j)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := OMA.ind_sum m (i.val + 1) 1 zero_le_one
  have h2 := OMA.ind_sum m (i.val - 1) 1 zero_le_one
  have h3 := OMA.ind_sum m (i.val + 2) a ha.le
  have h4 := OMA.ind_sum m (i.val - 2) a ha.le
  linarith

theorem OMA.first (n : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 128) (μ : ℂ)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (h : (A n a).mulVec v = μ • v) : v 0 ≠ 0 := by
  intro h0
  have hD := OMA.row_le (n + 1) a ha
  have wii : ∀ i : Fin (n + 1), edgeWeight a i i = 0 := by
    intro i
    unfold edgeWeight
    rw [if_neg (by omega), if_neg (by omega)]
  have hE : ∀ i, ∑ j, edgeWeight a i j * v j = ((∑ k, edgeWeight a i k) - μ) * v i := by
    intro i
    have h1 := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∀ j, A n a i j * v j
        = (if i = j then (∑ k, edgeWeight a i k) * v i else 0) - edgeWeight a i j * v j := by
      intro j
      unfold A
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, wii]
        ring
      · rw [if_neg hij, if_neg hij]
        ring
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_sub_distrib,
      Finset.sum_ite_eq Finset.univ i (fun _ => (∑ k, edgeWeight a i k) * v i),
      if_pos (Finset.mem_univ _)] at h1
    linear_combination (-1 : ℂ) * h1
  have hd : ∀ i : Fin (n + 1), ‖∑ k, edgeWeight a i k‖ ≤ 2 + 2 * a :=
    fun i => le_trans (norm_sum_le _ _) (hD i)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) => ‖v j‖)
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  have hmpos : 0 < ‖v m‖ := lt_of_lt_of_le (norm_pos_iff.2 hj0) (hm j0 (Finset.mem_univ _))
  have hμ : ‖(∑ k, edgeWeight a m k) - μ‖ ≤ 2 + 2 * a := by
    have h1 : ‖((∑ k, edgeWeight a m k) - μ) * v m‖ ≤ (2 + 2 * a) * ‖v m‖ := by
      rw [← hE m]
      calc ‖∑ j, edgeWeight a m j * v j‖ ≤ ∑ j, ‖edgeWeight a m j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖edgeWeight a m j‖ * ‖v m‖ := Finset.sum_le_sum (fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ _)) (norm_nonneg _))
        _ = (∑ j, ‖edgeWeight a m j‖) * ‖v m‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 + 2 * a) * ‖v m‖ := mul_le_mul_of_nonneg_right (hD m) (norm_nonneg _)
    rw [norm_mul] at h1
    exact le_of_mul_le_mul_right h1 hmpos
  have hB : ∀ i : Fin (n + 1), ‖(∑ k, edgeWeight a i k) - μ‖ ≤ 3 * (2 + 2 * a) := by
    intro i
    have e : (∑ k, edgeWeight a i k) - μ = (∑ k, edgeWeight a i k) - (∑ k, edgeWeight a m k)
        + ((∑ k, edgeWeight a m k) - μ) := by ring
    rw [e]
    have t1 := norm_add_le ((∑ k, edgeWeight a i k) - (∑ k, edgeWeight a m k))
      ((∑ k, edgeWeight a m k) - μ)
    have t2 := norm_sub_le (∑ k, edgeWeight a i k) (∑ k, edgeWeight a m k)
    linarith [hd i, hd m]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (n + 1) => ‖v j‖ * (32 : ℝ) ^ (n - j.val)) ⟨0, Finset.mem_univ _⟩
  have hk' : ∀ j : Fin (n + 1), ‖v j‖ * (32 : ℝ) ^ (n - j.val) ≤ ‖v k‖ * (32 : ℝ) ^ (n - k.val) :=
    fun j => hk j (Finset.mem_univ _)
  have hkpos : 0 < ‖v k‖ := by
    have h1 := hk' j0
    have h2 : 0 < ‖v j0‖ * (32 : ℝ) ^ (n - j0.val) := mul_pos (norm_pos_iff.2 hj0) (by positivity)
    have h3 : 0 < ‖v k‖ * (32 : ℝ) ^ (n - k.val) := lt_of_lt_of_le h2 h1
    by_contra hc
    have h4 : ‖v k‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [h4, zero_mul] at h3
    exact lt_irrefl _ h3
  have hk0 : k.val ≠ 0 := by
    intro hc
    have h1 : k = 0 := Fin.ext hc
    rw [h1, h0, norm_zero] at hkpos
    exact lt_irrefl _ hkpos
  have hkn := k.isLt
  have hL : ∀ j : Fin (n + 1), j.val < k.val → ‖v j‖ * 32 ≤ ‖v k‖ := by
    intro j hj
    have h1 := hk' j
    have e : n - j.val = (n - k.val) + (k.val - j.val) := by omega
    rw [e, pow_add] at h1
    have hQ : (32 : ℝ) ≤ 32 ^ (k.val - j.val) := by
      calc (32 : ℝ) = 32 ^ 1 := (pow_one _).symm
        _ ≤ 32 ^ (k.val - j.val) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hP : (0 : ℝ) < 32 ^ (n - k.val) := by positivity
    have h2 : ‖v j‖ * 32 * 32 ^ (n - k.val) ≤ ‖v k‖ * 32 ^ (n - k.val) := by
      calc ‖v j‖ * 32 * 32 ^ (n - k.val) = (‖v j‖ * 32 ^ (n - k.val)) * 32 := by ring
        _ ≤ (‖v j‖ * 32 ^ (n - k.val)) * 32 ^ (k.val - j.val) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg (norm_nonneg _) hP.le)
        _ = ‖v j‖ * (32 ^ (n - k.val) * 32 ^ (k.val - j.val)) := by ring
        _ ≤ ‖v k‖ * 32 ^ (n - k.val) := h1
    exact le_of_mul_le_mul_right h2 hP
  have hU : ∀ j : Fin (n + 1), j.val = k.val + 1 → ‖v j‖ ≤ 32 * ‖v k‖ := by
    intro j hj
    have h1 := hk' j
    have hjn := j.isLt
    have e : n - k.val = (n - j.val) + 1 := by omega
    rw [e, pow_succ] at h1
    have hP : (0 : ℝ) < 32 ^ (n - j.val) := by positivity
    have h2 : ‖v j‖ * 32 ^ (n - j.val) ≤ (32 * ‖v k‖) * 32 ^ (n - j.val) := by nlinarith [h1]
    exact le_of_mul_le_mul_right h2 hP
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r.val + 1 = k.val :=
    ⟨⟨k.val - 1, by omega⟩, by show k.val - 1 + 1 = k.val; omega⟩
  have wrk : edgeWeight a r k = 1 := by
    unfold edgeWeight
    rw [if_pos (Or.inl hr)]
  have hEr := hE r
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), wrk, one_mul] at hEr
  have hvk : v k = ((∑ k, edgeWeight a r k) - μ) * v r
      - ∑ j ∈ Finset.univ.erase k, edgeWeight a r j * v j := by
    linear_combination hEr
  have hterm : ∀ j ∈ Finset.univ.erase k, ‖edgeWeight a r j * v j‖
      ≤ ‖edgeWeight a r j‖ * (‖v k‖ / 32) + (if j.val = k.val + 1 then 32 * a * ‖v k‖ else 0) := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rw [norm_mul]
    rcases lt_or_gt_of_ne hjk' with hlt | hgt
    · rw [if_neg (by omega), add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith [hL j hlt]) (norm_nonneg _)
    · by_cases hj1 : j.val = k.val + 1
      · rw [if_pos hj1]
        have hw : ‖edgeWeight a r j‖ = a := by
          unfold edgeWeight
          rw [if_neg (by omega), if_pos (Or.inl (by omega)), Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ha]
        rw [hw]
        have h5 : a * ‖v j‖ ≤ a * (32 * ‖v k‖) := mul_le_mul_of_nonneg_left (hU j hj1) ha.le
        have h6 : 0 ≤ a * (‖v k‖ / 32) := by positivity
        linarith
      · rw [if_neg hj1, add_zero]
        have hw : edgeWeight a r j = 0 := by
          unfold edgeWeight
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hw, norm_zero, zero_mul, zero_mul]
  have hsum : ∑ j ∈ Finset.univ.erase k, ‖edgeWeight a r j * v j‖
      ≤ (2 + 2 * a) * (‖v k‖ / 32) + 32 * a * ‖v k‖ := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => ?_)) ?_
    · exact add_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (by split_ifs <;> positivity)
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have i1 := OMA.ind_sum (n + 1) (k.val + 1) (32 * a * ‖v k‖) (by positivity)
      have i2 := mul_le_mul_of_nonneg_right (hD r) (show 0 ≤ ‖v k‖ / 32 by positivity)
      linarith
  have hfinal : ‖v k‖ ≤ 3 * (2 + 2 * a) * (‖v k‖ / 32)
      + ((2 + 2 * a) * (‖v k‖ / 32) + 32 * a * ‖v k‖) := by
    conv_lhs => rw [hvk]
    refine le_trans (norm_sub_le _ _) ?_
    refine add_le_add ?_ (le_trans (norm_sum_le _ _) hsum)
    rw [norm_mul]
    have hr' : ‖v r‖ ≤ ‖v k‖ / 32 := by linarith [hL r (by omega)]
    exact mul_le_mul (hB r) hr' (norm_nonneg _) (by linarith)
  nlinarith [hfinal, hkpos, ha, ha', mul_pos hkpos (sub_pos.2 ha')]

theorem OMA.w_rev (n : ℕ) (a : ℝ) (i j : Fin (n + 1)) :
    edgeWeight a (Fin.rev i) (Fin.rev j) = edgeWeight a i j := by
  unfold edgeWeight
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> omega

theorem OMA.A_rev (n : ℕ) (a : ℝ) (i j : Fin (n + 1)) :
    A n a (Fin.rev i) (Fin.rev j) = A n a i j := by
  unfold A
  have hs : ∑ k, edgeWeight a (Fin.rev i) k = ∑ k, edgeWeight a i k :=
    (Equiv.sum_comp Fin.revPerm (fun k => edgeWeight a (Fin.rev i) k)).symm.trans
      (Finset.sum_congr rfl (fun k _ => OMA.w_rev n a i k))
  rw [hs, OMA.w_rev]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (fun h' => h (Fin.rev_injective h'))]

theorem OMA.solution : type_of% @OMA.S_mo_416732.main := by
  refine ⟨1 / 128, by norm_num, ?_⟩
  intro n a ha ha' μ v hv h
  refine ⟨OMA.first n a ha ha' μ v hv h, ?_⟩
  have h2 : (A n a).mulVec (fun i => v (Fin.rev i)) = μ • (fun i => v (Fin.rev i)) := by
    funext i
    have h1 := congrFun h (Fin.rev i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    exact (Finset.sum_congr rfl (fun j _ => by rw [← OMA.A_rev n a i j]; rfl)).trans
      (Equiv.sum_comp Fin.revPerm (fun j => A n a (Fin.rev i) j * v j))
  have hv2 : (fun i => v (Fin.rev i)) ≠ 0 := by
    intro hc
    apply hv
    funext i
    have h3 := congrFun hc (Fin.rev i)
    simpa using h3
  have h4 := OMA.first n a ha ha' μ _ hv2 h2
  simpa using h4
