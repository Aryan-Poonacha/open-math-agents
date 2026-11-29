import OMAStatements.S_mo_437455

open Finset

private theorem large (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 1 < n ∧ 2*c*Real.log n ≤ n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4*c+2)
  have hm' : 1 < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
  refine ⟨m^2,by nlinarith,?_⟩
  push_cast
  rw [Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by linarith)
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (show 0 ≤ (m:ℝ)-4*c by linarith),
    mul_nonneg hc.le (sub_nonneg.mpr hl)]

private def singles (n : ℕ) := (univ : Finset (Fin n)).map
  (⟨fun i => ({i} : Finset (Fin n)), Finset.singleton_injective⟩)

theorem OMA.solution : type_of% @OMA.S_mo_437455.main := by
  classical
  rintro ⟨c,hc,h⟩
  obtain ⟨n,hn,hnc⟩ := large c hc
  obtain ⟨g,hcover,hcost⟩ := h n hn (1/2) (by norm_num) (by norm_num) (singles n)
  let q := (1/2 : ℝ)/(c*Real.log n)
  have hd : 0 < c*Real.log n := mul_pos hc (Real.log_pos (by exact_mod_cast hn))
  have hq : 0 ≤ q := (div_pos (by norm_num) hd).le
  have hlow : 1 ≤ ∑ B ∈ g, q^B.card := by
    by_cases he : ∅ ∈ g
    · simpa using (single_le_sum (f := fun B : Finset (Fin n) => q^B.card)
        (fun _ _ => pow_nonneg hq _) he)
    · have hs : singles n ⊆ g := by
        intro A hA
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B,hB,hsub⟩ := hcover _ hA
        rcases Finset.subset_singleton_iff.mp hsub with rfl|rfl
        · exact (he hB).elim
        · exact hB
      calc
        1 ≤ (n:ℝ)*q := by
          dsimp [q]
          rw [← mul_div_assoc, le_div_iff₀ hd]
          linarith
        _ = ∑ B ∈ singles n, q^B.card := by simp [singles]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg hq _)
  let w (A : Finset (Fin n)) : ℝ := if ((singles n) ∩ A.powerset).card = 0 then 0 else
    (1/2:ℝ)^A.card*(1-1/2:ℝ)^(n-A.card)
  have half : 1-(1/2:ℝ) = 1/2 := by norm_num
  have hA (A : Finset (Fin n)) : w A ≤ (1/2:ℝ)^n := by
    dsimp [w]
    split
    · positivity
    · rw [half,←pow_add,Nat.add_sub_of_le (card_finset_fin_le A)]
  have hem : w ∅ = 0 := by simp [w,singles]
  have hprob : ∑ A, w A < 1 := calc
    _ < ∑ _A : Finset (Fin n), (1/2:ℝ)^n := by
      apply sum_lt_sum (fun A _ => hA A)
      exact ⟨∅,mem_univ _,hem ▸ (pow_pos (by norm_num : (0:ℝ) < 1/2) n)⟩
    _ = 1 := by simp [Fintype.card_finset,nsmul_eq_mul,←mul_pow]
  exact hprob.not_ge (hlow.trans hcost)
