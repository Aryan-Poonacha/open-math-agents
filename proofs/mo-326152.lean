import OMAStatements.S_mo_326152

/- Lucia's 2019-03-23 comment on MathOverflow identifies arbitrarily large and
small values of Dirichlet L-functions. Only the Lean formalization is claimed
as this submission's own. -/
namespace OMA.MO326152

open OMA.S_mo_326152 Filter Topology
open scoped BigOperators


private theorem coeff_mod (d n : ℕ) : coeff d (n % (4*d)) = coeff d n := by
  have hm : (n % (4*d)) % 2 = n % 2 :=
    Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  by_cases ho : Odd n
  · have ho' : Odd (n % (4*d)) := Nat.odd_iff.mpr (hm.trans (Nat.odd_iff.mp ho))
    simp only [coeff, if_pos ho, if_pos ho']
    simpa using (jacobiSym.mod_right (-(d : ℤ)) ho).symm
  · have ho' : ¬ Odd (n % (4*d)) := fun h => ho (Nat.odd_iff.mpr (hm.symm.trans (Nat.odd_iff.mp h)))
    simp [coeff, ho, ho']

private theorem coeff_mul (d m n : ℕ) : coeff d (m*n) = coeff d m * coeff d n := by
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · simp [coeff, hm, hn, hm.mul hn, jacobiSym.mul_right' _ (show m ≠ 0 by rintro rfl; simp at hm) (show n ≠ 0 by rintro rfl; simp at hn)]
  all_goals simp [coeff, Nat.odd_mul, *]

private def char (m : ℕ) : DirichletCharacter ℂ (4*(m+1)) where
  toFun a := (coeff (m+1) a.val : ℂ)
  map_one' := by
    have : Fact (1 < 4*(m+1)) := ⟨by omega⟩
    simp [ZMod.val_one, coeff]
  map_mul' a b := by
    rw [ZMod.val_mul, coeff_mod, coeff_mul, Int.cast_mul]
  map_nonunit' a ha := by
    rw [← ZMod.natCast_zmod_val a] at ha
    rw [ZMod.isUnit_iff_coprime] at ha
    by_cases ho : Odd a.val
    · have hn : ¬ a.val.Coprime (m+1) := by
        intro h
        apply ha
        apply Nat.Coprime.mul_right _ h
        simpa using (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
          (Nat.coprime_two_right.mpr ho)
      let : NeZero a.val := ⟨by intro hh; simp [hh] at ho⟩
      simp only [coeff, if_pos ho]
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr, Int.cast_zero]
      simpa only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm (m+1), Nat.Coprime] using hn
    · simp [coeff, ho]

private theorem char_nat (m n : ℕ) : char m n = (coeff (m+1) n : ℂ) := by
  change (coeff (m+1) (n : ZMod (4*(m+1))).val : ℂ) = _
  rw [ZMod.val_natCast, coeff_mod]

private theorem value_eq (m : ℕ) : value m = ((char m).LFunction 1).re := rfl

private theorem char_ne (m : ℕ) : char m ≠ 1 := by
  let t := 4*(m+1)-1
  have ht3 : t % 4 = 3 := by dsimp [t]; omega
  have ho : Odd t := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three ht3)
  have htwo : (2 : ℤ).gcd t = 1 := by
    simpa [Int.gcd, Nat.gcd_comm, Nat.Coprime] using (Nat.coprime_two_right.mpr ho)
  have heq : jacobiSym (-((m+1 : ℕ) : ℤ)) t = -1 := by
    calc
      _ = jacobiSym ((2 : ℤ)^2 * -((m+1 : ℕ) : ℤ)) t := by
        rw [jacobiSym.mul_left, jacobiSym.sq_one' htwo, one_mul]
      _ = jacobiSym (-1) t := by
        apply jacobiSym.mod_left'
        have ht : (t : ℤ) = 4*((m : ℤ)+1)-1 := by dsimp [t]; omega
        push_cast
        rw [ht]
        apply Int.ModEq.symm
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-1, by ring⟩
      _ = -1 := (jacobiSym.at_neg_one ho).trans (ZMod.χ₄_nat_three_mod_four ht3)
  have hu : IsUnit (t : ZMod (4*(m+1))) := by
    rw [ZMod.isUnit_iff_coprime]
    have ht : 4*(m+1) = t+1 := by dsimp [t]; omega
    rw [ht]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  intro h
  have hh := char_nat m t
  rw [h, MulChar.one_apply hu, coeff, if_pos ho, heq] at hh
  norm_num at hh

private noncomputable def fac (a : ℤ) (p : Nat.Primes) (s : ℝ) : ℝ :=
  (1 - (a : ℝ) * (p.val : ℝ) ^ (-s))⁻¹

private theorem fac_pos {a : ℤ} (ha : a ≤ 1) (p : Nat.Primes) {s : ℝ} (hs : 0 < s) :
    0 < fac a p s := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hpos := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p.val) (-s)
  have hlt : (p.val : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  exact inv_pos.mpr (by nlinarith)

private theorem coeff_le (d n : ℕ) : coeff d n ≤ 1 := by
  unfold coeff
  split
  · rcases jacobiSym.trichotomy (-(d : ℤ)) n with h | h | h <;> omega
  · decide

private theorem cast_fac (a : ℤ) (p : Nat.Primes) (s : ℝ) :
    (fac a p s : ℂ) = (1 - (a : ℂ) * (p.val : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  simp [fac, Complex.ofReal_cpow (Nat.cast_nonneg p.val)]

private theorem prod_char (m : ℕ) {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => fac (coeff (m+1) p.val) p s)
      (((char m).LFunction (s : ℂ)).re) := by
  have h := (char m).LSeries_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
  rw [← DirichletCharacter.LFunction_eq_LSeries] at h
  · have hc : HasProd (fun p : Nat.Primes => (fac (coeff (m+1) p.val) p s : ℂ))
        ((char m).LFunction (s : ℂ)) := by
      simpa only [cast_fac, char_nat] using h
    simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hc
  · simpa using hs

private theorem cast_L (m : ℕ) {s : ℝ} (hs : 1 < s) :
    ((((char m).LFunction (s : ℂ)).re : ℝ) : ℂ) = (char m).LFunction (s : ℂ) := by
  have h := (char m).LSeries_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
  rw [← DirichletCharacter.LFunction_eq_LSeries] at h
  · apply tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp (prod_char m hs))
    simpa only [HasProd, Function.comp_def, Complex.ofReal_prod, cast_fac, char_nat] using h
  · simpa using hs

private theorem L_tendsto (m : ℕ) :
    Tendsto (fun s : ℝ => (char m).LFunction (s : ℂ)) (𝓝[>] 1) (𝓝 ((char m).LFunction 1)) := by
  apply ((char m).differentiableAt_LFunction _ (Or.inr (char_ne m))).continuousAt.tendsto.comp
  exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem value_pos (m : ℕ) : 0 < value m := by
  have h := (Complex.continuous_re.tendsto _).comp (L_tendsto m)
  have hn : 0 ≤ value m := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply ge_of_tendsto (prod_char m hs)
    exact Eventually.of_forall fun F => Finset.prod_nonneg (fun p _ =>
      (fac_pos (coeff_le _ _) p (by exact lt_trans zero_lt_one hs)).le)
  refine lt_of_le_of_ne hn ?_
  intro he
  have hc : (value m : ℂ) = (char m).LFunction 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_ofReal.tendsto _).comp h) (L_tendsto m)
    filter_upwards [self_mem_nhdsWithin] with s hs using cast_L m hs
  exact DirichletCharacter.LFunction_apply_one_ne_zero (char_ne m) (by simpa [← he] using hc.symm)

private theorem square_char (m q : ℕ) (hq : m+1 = q^2) :
    char m = DirichletCharacter.changeLevel (show 4 ∣ 4*(m+1) by simp) (char 0) := by
  apply MulChar.ext
  intro u
  let a := (u.val : ZMod (4*(m+1))).val
  have hu : IsUnit (a : ZMod (4*(m+1))) := by simp [a]
  have hcop := (ZMod.isUnit_iff_coprime _ _).mp hu
  have hqcop : q.Coprime a := by
    have hd := Nat.Coprime.of_dvd_right (show q ∣ 4*(m+1) by rw [hq, sq]; exact dvd_mul_of_dvd_right (dvd_mul_right q q) _) hcop
    exact hd.symm
  have hsq : jacobiSym ((q : ℤ)^2) a = 1 := jacobiSym.sq_one' (by simpa [Int.gcd] using hqcop)
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hval : (u.val : ZMod (4*(m+1))) = a := (ZMod.natCast_zmod_val _).symm
  rw [hval, ZMod.cast_natCast (by simp : 4 ∣ 4*(m+1)), char_nat, char_nat]
  congr 1
  by_cases ho : Odd a
  · simp only [coeff, if_pos ho, hq, Nat.cast_pow, Nat.reduceAdd, Nat.cast_one]
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, hsq, mul_one]
  · simp [coeff, ho]

private theorem bound_bad (M : ℝ) (hb : ∀ m, value m ≤ M) (F : Finset ℕ)
    (hp : ∀ p ∈ F, p.Prime) (hbad : ∀ p ∈ F, coeff 1 p = -1) :
    (∏ p ∈ F, (1 + (p : ℝ)⁻¹)) ≤ M / value 0 := by
  let q := ∏ p ∈ F, p
  have hq : 0 < q := Finset.prod_pos (fun p h => (hp p h).pos)
  let m := q^2-1
  have hqm : m+1 = q^2 := by dsimp [m]; have := Nat.pow_pos hq (n := 2); omega
  have hsq := square_char m q hqm
  have hlevel := DirichletCharacter.LFunction_changeLevel
    (show 4 ∣ 4*(m+1) by simp) (char 0) (s := 1) (.inl (char_ne 0))
  rw [← hsq] at hlevel
  have hF : (4*(m+1)).primeFactors = insert 2 F := by
    rw [Nat.primeFactors_mul (by decide) (by omega), hqm, Nat.primeFactors_pow _ (by decide)]
    have hf : q.primeFactors = F := Nat.primeFactors_prod hp
    rw [hf, show Nat.primeFactors 4 = {2} by rw [show 4 = 2^2 by decide, Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors], Finset.singleton_union]
  have h2 : 2 ∉ F := by intro h; have hh := hbad 2 h; norm_num [coeff] at hh
  have hc (p : ℕ) : char 0 p = (coeff 1 p : ℂ) := char_nat _ _
  have h2c : char 0 (2 : ℕ) = 0 := by rw [hc]; norm_num [coeff]
  rw [hF, Finset.prod_insert h2] at hlevel
  simp only [h2c, zero_mul, sub_zero, one_mul] at hlevel
  have hprod : (∏ p ∈ F, (1 - char 0 p * (p : ℂ) ^ (-(1 : ℂ)))) =
      ((∏ p ∈ F, (1 + (p : ℝ)⁻¹) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p h
    simp [hc, hbad p h, Complex.cpow_neg_one]
  rw [hprod] at hlevel
  have hv : value m = value 0 * ∏ p ∈ F, (1 + (p : ℝ)⁻¹) := by
    simpa only [value_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re hlevel
  apply (le_div_iff₀ (value_pos 0)).mpr
  rw [mul_comm, ← hv]
  exact hb m

private theorem local_bound (p : Nat.Primes) {s : ℝ} (hs : 1 < s) :
    fac 1 p s ≤ fac (coeff 1 p.val) p s *
      (if p.val = 2 then 2 else 1) *
      (if coeff 1 p.val = -1 then 1 + (p.val : ℝ)⁻¹ else 1)^3 := by
  let x := (p.val : ℝ)^(-s)
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hxi : x ≤ (p.val : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hx2 : x ≤ 1/2 := hxi.trans (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp)
  by_cases h2 : p.val = 2
  · have hc : coeff 1 p.val = 0 := by rw [h2]; norm_num [coeff]
    rw [if_pos h2, hc]
    simp only [fac, Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, inv_one,
      show (0 : ℤ) ≠ -1 by decide, if_false, one_pow, mul_one]
    change (1-x)⁻¹ ≤ 2
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · have ho := p.property.odd_of_ne_two h2
    have hcases : coeff 1 p.val = 1 ∨ coeff 1 p.val = -1 := by
      simp only [coeff, if_pos ho, Nat.cast_one]
      apply jacobiSym.eq_one_or_neg_one
      simp
    rw [if_neg h2, mul_one]
    rcases hcases with h | h
    · simp [h]
    · rw [if_pos h, h]
      change (1 - (1 : ℤ) * x)⁻¹ ≤ (1 - ((-1 : ℤ) : ℝ) * x)⁻¹ * (1 + (p.val : ℝ)⁻¹)^3
      norm_num only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, sub_neg_eq_add]
      trans (1 + x)⁻¹ * (1 + x)^3
      · rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), inv_mul_eq_div, div_le_iff₀ (by linarith)]
        have hxx : x*x ≤ x/2 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx2)]
        have hxxx : x*x*x ≤ x*x/2 := by nlinarith [mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.mpr hx2)]
        have h4 : x*x*x*x ≤ x*x*x/2 := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hx.le hx.le) hx.le) (sub_nonneg.mpr hx2)]
        nlinarith
      · gcongr

private theorem zeta_prod {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => fac 1 p s) (riemannZeta (s : ℂ)).re := by
  have hc : HasProd (fun p : Nat.Primes => (fac 1 p s : ℂ)) (riemannZeta (s : ℂ)) := by
    simpa only [cast_fac, Int.cast_one, one_mul] using
      (riemannZeta_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs))
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hc

private theorem zeta_bound (M : ℝ) (hb : ∀ m, value m ≤ M) {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re ≤ ((char 0).LFunction (s : ℂ)).re * 2 * (M / value 0)^3 := by
  classical
  apply le_of_tendsto_of_tendsto' (zeta_prod hs) (((prod_char 0 hs).mul_const 2).mul_const _)
  intro F
  let B := F.filter fun p => coeff 1 p.val = -1
  let E : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hbF := bound_bad M hb (B.map E) (by
    intro n h; obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h; exact p.property) (by
    intro n h; obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp h; exact (Finset.mem_filter.mp hp).2)
  rw [Finset.prod_map] at hbF
  change (∏ p ∈ B, (1 + (p.val : ℝ)⁻¹)) ≤ M / value 0 at hbF
  have h2 : (∏ p ∈ F, (if p.val = 2 then (2 : ℝ) else 1)) ≤ 2 := by
    change (∏ p ∈ F, (if E p = 2 then (2 : ℝ) else 1)) ≤ 2
    rw [← Finset.prod_map (f := fun n : ℕ => if n = 2 then (2 : ℝ) else 1)]
    simp only [Finset.prod_ite_eq']
    split <;> norm_num
  have hpF : 0 ≤ ∏ p ∈ F, fac (coeff 1 p.val) p s :=
    Finset.prod_nonneg fun p _ => (fac_pos (coeff_le _ _) p (by linarith)).le
  calc
    _ ≤ ∏ p ∈ F, (fac (coeff 1 p.val) p s *
        (if p.val = 2 then 2 else 1) *
        (if coeff 1 p.val = -1 then 1 + (p.val : ℝ)⁻¹ else 1)^3) :=
      Finset.prod_le_prod (fun p _ => (fac_pos (by decide) p (by linarith)).le) (fun p _ => local_bound p hs)
    _ = (∏ p ∈ F, fac (coeff 1 p.val) p s) *
        (∏ p ∈ F, (if p.val = 2 then 2 else 1)) *
        (∏ p ∈ B, (1 + (p.val : ℝ)⁻¹))^3 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_filter]
    _ ≤ _ := by
      dsimp only [Function.comp_apply]
      gcongr


end OMA.MO326152

open OMA.MO326152 OMA.S_mo_326152 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_326152.main := by
  refine ⟨?_, fun m => (value_pos m).le⟩
  rintro ⟨M, hM⟩
  have hb (m : ℕ) := hM (Set.mem_range_self m)
  let C := 2 * (M / value 0)^3
  have h₀ : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝[>] (1 : ℝ))).mono_right nhdsWithin_le_nhds |>.sub_const 1
  have hR := (Complex.continuous_re.tendsto _).comp (L_tendsto 0)
  have hRight : Tendsto (fun s : ℝ => (s-1) * (((char 0).LFunction s).re * C))
      (𝓝[>] 1) (𝓝 0) := by simpa using h₀.mul (hR.mul_const C)
  have hLeft : Tendsto (fun s : ℝ => (s-1) * (riemannZeta (s : ℂ)).re)
      (𝓝[>] 1) (𝓝 1) := by
    have hCast : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      intro s hs
      simpa using (ne_of_gt hs)
    have ht := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp hCast)
    simpa [Function.comp_def, Complex.mul_re] using ht
  have hj : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hLeft hRight (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply mul_le_mul_of_nonneg_left _ (by exact sub_nonneg.mpr (le_of_lt hs))
    simpa only [C, ← mul_assoc] using zeta_bound M hb hs)
  linarith
