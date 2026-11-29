import OMAStatements.S_mo_255103

open MvPolynomial OMA.S_mo_255103

namespace BoundedIdeal

abbrev R := MvPolynomial ℕ ℚ

def idx (n j : ℕ) := Nat.pair n j + 1

noncomputable def y (n j : ℕ) : R := X (idx n j)

noncomputable def row (n : ℕ) : R := ∑ j ∈ Finset.range (n+1), y n j

noncomputable def factorP (j : ℕ) : R := X 0 - C (j : ℚ)

noncomputable def I : Ideal R := Ideal.span (Set.range row)

noncomputable def J : Ideal R := Ideal.span (Set.range (fun p : ℕ × ℕ => factorP p.2 * y p.1 p.2))

noncomputable def base : R →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

noncomputable def slope (n j : ℕ) : R →+ Polynomial ℚ :=
  base.toAddMonoidHom.comp (pderiv (idx n j)).toLinearMap.toAddMonoidHom

theorem slope_mul (n j : ℕ) (a b : R) :
    slope n j (a*b) = slope n j a * base b + base a * slope n j b := by
  simp [slope]
  ring

theorem base_y (n j : ℕ) : base (y n j) = 0 := by simp [y,idx,base]

theorem base_row (n : ℕ) : base (row n) = 0 := by simp [row,base_y]

theorem base_factor (j : ℕ) : base (factorP j) = Polynomial.X - Polynomial.C (j : ℚ) := by
  simp [base,factorP]

theorem slope_y (n j m k : ℕ) : slope n j (y m k) = if m=n ∧ k=j then 1 else 0 := by
  simp [slope, y, Pi.single_apply, idx, Nat.pair_eq_pair, apply_ite]

theorem slope_row {n j : ℕ} (hj : j ≤ n) (m : ℕ) :
    slope n j (row m) = if m = n then 1 else 0 := by
  by_cases h : m=n
  · subst m; simp [row,slope_y,Finset.mem_range, Nat.lt_succ_of_le hj]
  · simp [row,slope_y,h]

theorem on_span {A : Type*} [CommRing A] (e : R →+* A) (D : R →+ A)
    (mulD : ∀ a b, D (a*b) = D a * e b + e a * D b)
    {S : Set R} (gen : ∀ f ∈ S, e f = 0 ∧ D f = 0) {f : R} (hf : f ∈ Ideal.span S) :
    e f = 0 ∧ D f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact gen _ hf
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1,ha.2,hb.1,hb.2]
  | smul a b _ hb => simp [smul_eq_mul, mulD, hb.1, hb.2]

theorem on_I {n j : ℕ} (hj : j ≤ n) {f : R} (hf : f ∈ I) :
    base f = 0 ∧ slope n j f = slope n 0 f := by
  have h := on_span base (slope n j - slope n 0)
    (fun a b => by simp [slope_mul]; ring)
    (S := Set.range row)
    (by rintro _ ⟨m,rfl⟩; simp [base_row, slope_row hj, slope_row (Nat.zero_le n)])
    hf
  exact ⟨h.1,sub_eq_zero.mp h.2⟩

theorem on_J {n j : ℕ} {f : R} (hf : f ∈ J) : (slope n j f).eval (j : ℚ) = 0 := by
  let E := Polynomial.evalRingHom (j : ℚ)
  have h := on_span (E.comp base) (E.toAddMonoidHom.comp (slope n j))
    (fun a b => by simp [slope_mul])
    (S := Set.range (fun p : ℕ × ℕ => factorP p.2 * y p.1 p.2))
    (by
      rintro _ ⟨⟨m,k⟩,rfl⟩
      by_cases h : m=n ∧ k=j
      · obtain ⟨rfl,rfl⟩ := h
        simp [E,slope_mul,base_y,base_factor]
      · simp [E,slope_mul,base_y,base_factor,slope_y,h])
    hf
  exact h.2

theorem slope_degree (n j : ℕ) (f : R) : (slope n j f).natDegree ≤ f.totalDegree := by
  calc
    _ = (∑ d ∈ f.support, slope n j (monomial d (coeff d f))).natDegree := by rw [← map_sum, support_sum_monomial_coeff]
    _ ≤ _ := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro d hd
      change (base ((pderiv (idx n j)) (monomial d (coeff d f)))).natDegree ≤ _
      rw [pderiv_monomial]
      let m := d - Finsupp.single (idx n j) 1
      let v (i : ℕ) : Polynomial ℚ := if i=0 then Polynomial.X else 0
      change ((eval₂Hom Polynomial.C v) (monomial m _)).natDegree ≤ _
      rw [eval₂Hom_monomial]
      apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ i ∈ m.support, m i := by
          apply Finset.sum_le_sum
          intro i _
          apply Polynomial.natDegree_pow_le.trans
          have : (v i).natDegree ≤ 1 := by by_cases h : i=0 <;> simp [v,h]
          simpa using Nat.mul_le_mul_left (m i) this
        _ ≤ d.sum (fun _ e => e) := Finsupp.degree_mono (show m ≤ d from tsub_le_self)
        _ ≤ f.totalDegree := le_totalDegree hd

theorem bounded_I : GeneratedInFiniteDegree I := by
  refine ⟨_, 1, rfl, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact totalDegree_finsetSum_le (fun j _ => (totalDegree_X (R := ℚ) (idx n j)).le)

theorem bounded_J : GeneratedInFiniteDegree J := by
  refine ⟨_,2,rfl,?_⟩
  rintro _ ⟨⟨n,j⟩, rfl⟩
  apply (totalDegree_mul _ _).trans
  have h : (factorP j).totalDegree ≤ 1 := by
    unfold factorP
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_neg,totalDegree_C]; decide)
  simpa [y,totalDegree_X] using Nat.add_le_add_right h 1

theorem high_degree (d : ℕ) {f : R} (hi : f ∈ I) (hj : f ∈ J) (hdeg : f.totalDegree ≤ d) :
    base f = 0 ∧ slope d 0 f = 0 := by
  refine ⟨(on_I (Nat.zero_le d) hi).1, ?_⟩
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (slope d 0 f)
    (f := (fun j : Fin (d+1) => (j.val : ℚ)))
  · intro a b he
    change (a.val : ℚ) = b.val at he
    exact Fin.ext (Nat.cast_injective he)
  · intro j
    rw [← (on_I (Nat.le_of_lt_succ j.isLt) hi).2]
    exact on_J hj
  · simpa using Nat.lt_succ_of_le ((slope_degree d 0 f).trans hdeg)

theorem intersection_unbounded : ¬ GeneratedInFiniteDegree (I ⊓ J) := by
  rintro ⟨S, d, hS, hdeg⟩
  have vanishes {f : R} (hf : f ∈ I ⊓ J) : slope d 0 f = 0 := by
    apply (on_span base (slope d 0) (slope_mul _ _) (S := S) ?_ (hS.symm ▸ hf)).2
    intro a ha
    have both : a ∈ I ⊓ J := hS ▸ Ideal.subset_span ha
    exact high_degree d both.1 both.2 (hdeg _ ha)
  let Q : R := ∏ j ∈ Finset.range (d+1), factorP j
  have inI : Q * row d ∈ I := I.mul_mem_left _ (Ideal.subset_span ⟨d,rfl⟩)
  have inJ : Q * row d ∈ J := by
    rw [row,Finset.mul_sum]
    apply J.sum_mem
    intro j hj
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem factorP hj
    change Q = factorP j * c at hc
    rw [hc, mul_comm (factorP j) c, mul_assoc]
    exact J.mul_mem_left c (Ideal.subset_span ⟨(d,j),rfl⟩)
  have hit := vanishes (f := Q*row d) ⟨inI,inJ⟩
  simp [slope_mul,base_row,slope_row (Nat.zero_le d)] at hit
  have nz : base Q ≠ 0 := by
    change base (∏ j ∈ Finset.range (d+1), factorP j) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => base_factor j ▸ Polynomial.X_sub_C_ne_zero _
  exact nz hit

end BoundedIdeal

theorem OMA.solution : type_of% @OMA.S_mo_255103.main := by
  intro h
  exact BoundedIdeal.intersection_unbounded
    (h ℚ BoundedIdeal.I BoundedIdeal.J BoundedIdeal.bounded_I BoundedIdeal.bounded_J)
