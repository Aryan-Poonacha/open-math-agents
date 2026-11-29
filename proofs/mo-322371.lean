import OMAStatements.S_mo_322371

open Polynomial OMA.S_mo_322371
open scoped RatFunc LaurentSeries

private noncomputable def digits (n _m : ℕ) : Bool := by
  classical
  exact decide (∃ j : ℕ, 2 ≤ j ∧ j.factorial = n)

private theorem dig (n m : ℕ) : digits n m = true ↔ ∃ j : ℕ, 2 ≤ j ∧ j.factorial = n := by
  classical
  simp [digits]

private theorem evalDegree {K : Type*} [Field K] (P : Polynomial (Polynomial K)) :
    ∃ a b : ℕ, ∀ q : Polynomial K, (P.eval q).natDegree ≤ a*q.natDegree+b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,hp⟩ := hp
    obtain ⟨c,d,hq⟩ := hq
    refine ⟨a+c,b+d,fun z => ?_⟩
    rw [eval_add]
    have hpz := hp z
    have hqz := hq z
    apply (natDegree_add_le _ _).trans
    rw [max_le_iff,add_mul]
    constructor <;> omega
  | monomial n c =>
    refine ⟨n,c.natDegree,fun z => ?_⟩
    rw [eval_monomial]
    exact (natDegree_mul_le).trans (by linarith [natDegree_pow_le (p := z) (n := n)])

private theorem noRelation {P : Polynomial (Polynomial ℚ_[2])} (hp : P ≠ 0) :
    P.eval₂ Polynomial.coeToPowerSeries.ringHom (diag digits) ≠ 0 := by
  classical
  intro he
  let G := diag digits
  obtain ⟨a,b,hab⟩ := evalDegree P
  let R := P.roots.toFinset.sup Polynomial.natDegree
  let j := a + b + R + 2
  let l := j.factorial
  let N := (j+1).factorial
  let q := PowerSeries.trunc (l+1) G
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hlj : j ≤ l := Nat.self_le_factorial _
  have hNl : N = (j+1)*l := Nat.factorial_succ _
  have hqdeg : q.natDegree = l := by
    apply le_antisymm (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt G l))
    apply Polynomial.le_natDegree_of_ne_zero
    have hd := (dig l l).2 ⟨j,hj,rfl⟩
    simp [PowerSeries.coeff_trunc,G,diag,hd]
  have hlow : (P.eval q).natDegree < N := by
    have h := hab q
    rw [hqdeg] at h
    have hja : a+1 ≤ j := by dsimp [j]; omega
    have hb : b < l := by dsimp [j] at hlj; omega
    rw [hNl]
    nlinarith [Nat.mul_le_mul_right l hja]
  have hdiff : PowerSeries.X^N ∣ ((q : PowerSeries ℚ_[2]) - G) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,sub_eq_zero]
    by_cases h : n < l+1
    · rw [if_pos h]
    · rw [if_neg h]
      have hd : digits n n ≠ true := by
        rintro hd
        obtain ⟨k,_,hk⟩ := (dig n n).1 hd
        by_cases hkj : k ≤ j
        · have hh := Nat.factorial_le hkj
          dsimp [l] at h
          omega
        · have hh := Nat.factorial_le (show j+1 ≤ k by omega)
          dsimp [N] at hn
          omega
      simp [G,diag,hd]
  let φ : Polynomial ℚ_[2] →+* PowerSeries ℚ_[2] := Polynomial.coeToPowerSeries.ringHom
  have hdvd := hdiff.trans (Polynomial.sub_dvd_eval_sub (φ q) G (P.map φ))
  have hev : (P.map φ).eval G = 0 := by rwa [Polynomial.eval_map]
  rw [hev,sub_zero,Polynomial.eval_map_apply] at hdvd
  have hroot : P.eval q = 0 := by
    apply Polynomial.ext
    intro n
    by_cases hn : n < N
    · have h := PowerSeries.X_pow_dvd_iff.mp hdvd n hn
      simpa [φ] using h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.coeff_zero]
  have hmem : q ∈ P.roots.toFinset := by simpa [Polynomial.mem_roots hp] using hroot
  have hr : q.natDegree ≤ R := Finset.le_sup hmem
  rw [hqdeg] at hr
  dsimp [j] at hlj
  omega

theorem OMA.solution : type_of% @OMA.S_mo_322371.main := by
  classical
  let term (n : ℕ) : ℤ_[2] := if digits n n then 2^n else 0
  have hs : Summable term := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => ((2:ℝ)⁻¹)^n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro n
    dsimp [term]
    split
    · rw [show (2:ℤ_[2]) = ((2:ℕ):ℤ_[2]) by norm_num, PadicInt.norm_p_pow]
      simp [zpow_neg,inv_pow]
    · simp
  let c := ∑' n, term n
  let f : PowerSeries ℤ_[2] := PowerSeries.mk (fun _ => c)
  refine ⟨digits,f,c,?_,?_,?_⟩
  · intro m
    simpa [f,term,digits,c] using hs.hasSum
  · rw [sub_mul,one_mul]
    ext n
    cases n with
    | zero => simp [f]
    | succ n => simp [f,PowerSeries.coeff_succ_X_mul]
  · intro ha
    have h' := (IsFractionRing.isAlgebraic_iff (Polynomial ℚ_[2]) (RatFunc ℚ_[2]) (LaurentSeries ℚ_[2])).mpr ha
    obtain ⟨P,hp,hP⟩ := h'
    apply noRelation hp
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero]
    rw [Polynomial.aeval_def] at hP
    convert hP using 1
    rw [Polynomial.hom_eval₂]
    rfl

