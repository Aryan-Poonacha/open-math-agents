import OMAStatements.S_mo_484626

open OMA.S_mo_484626 Set

private theorem distLower (x : ℝ) (q : ℚ) (hq : q ∈ Ioo 0 1) :
    1/(q.den:ℝ) ≤ fareyDist x q := by
  have h : sSup {n | common x q n} ≤ q.den - 1 := by
    apply csSup_le'
    rintro n ⟨_,a,_,b,_,hgap,_,hab⟩
    have hn : ¬ q.den ≤ n := fun hd => hgap q ⟨hq.1.le,hq.2.le,hd⟩ hab
    omega
  have hh : sSup {n | common x q n} + 1 ≤ q.den := by have := q.pos; omega
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hh

theorem OMA.solution : type_of% @OMA.S_mo_484626.main := by
  rintro x _ _ α hα ⟨C,hC,hinf⟩
  let N := ⌈C⌉₊
  let ratios := fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ)
  apply hinf
  apply (((Set.finite_Icc (0:ℤ) (N:ℤ)).prod (Set.finite_Iic N)).image ratios).subset
  rintro q ⟨hq,hd⟩
  have hden : (1:ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hpos : (0:ℝ) < q.den := by positivity
  have hpow : (q.den:ℝ)^2 ≤ (q.den:ℝ)^α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hden hα.le
  have hbound := (distLower x q hq).trans (hd.trans (div_le_div_of_nonneg_left hC.le (by positivity) hpow))
  have hnum : (q.den:ℝ) ≤ C := by
    field_simp at hbound
    nlinarith
  have hn : q.den ≤ N := by exact_mod_cast hnum.trans (Nat.le_ceil C)
  have hnum' := Rat.num_lt_denom_iff.mpr hq.2
  exact ⟨(q.num,q.den),⟨⟨Rat.num_nonneg.mpr hq.1.le,by omega⟩,hn⟩,Rat.num_div_den q⟩

