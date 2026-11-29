import OMAStatements.S_mo_293674

namespace OMA.S_mo_293674
open Real Finset

private theorem fiberMoment {n : ℕ} (j : Fin n) (t : ℝ) :
    (∑ f : Fin n → Fin n, exp (t * fiberSize f j)) = ((n : ℝ) + (exp t-1))^n := by
  classical
  let w (x : Fin n) : ℝ := if x=j then exp t else 1
  have hf (f : Fin n → Fin n) : exp (t * fiberSize f j) = ∏ i, w (f i) := by
    rw [mul_comm, Real.exp_nat_mul]
    simp only [w, ← Finset.prod_filter, Finset.prod_const, fiberSize]
  have hw (x : Fin n) : w x = 1 + (if x=j then exp t-1 else 0) := by
    by_cases h : x=j <;> simp [w,h]
  simp_rw [hf]
  rw [← Fintype.sum_pow]
  congr 1
  simp [hw, Finset.sum_add_distrib]

private theorem logBound {n : ℕ} (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    t * expected n ≤ log n + (exp t-1) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let D := (n : ℝ)^n
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD : 0 < D := pow_pos hN _
  have hsum : (∑ _f : Fin n → Fin n, D⁻¹) = 1 := by
    simp [D, hN.ne']
  have he (f : Fin n → Fin n) :
      exp (t * macc f) ≤ ∑ j, exp (t * fiberSize f j) := by
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fiberSize f)
    change exp (t * (Finset.univ.sup (fiberSize f) : ℕ)) ≤ _
    rw [e]
    exact Finset.single_le_sum (f := fun j ↦ exp (t * fiberSize f j)) (fun _ _ ↦ (exp_pos _).le) hi
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin n → Fin n ↦ D⁻¹)
    (p := fun f ↦ t * (macc f : ℝ)) (fun _ _ ↦ (inv_pos.mpr hD).le) hsum (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have heq : D⁻¹ * (t * ∑ f : Fin n → Fin n, (macc f : ℝ)) = t * expected n := by
    unfold expected; dsimp [D]; ring
  rw [heq] at hj
  have hupper : (∑ f : Fin n → Fin n, exp (t * macc f)) ≤ n * ((n:ℝ)+(exp t-1))^n := by
    calc
      _ ≤ ∑ f : Fin n → Fin n, ∑ j, exp (t * fiberSize f j) := Finset.sum_le_sum fun f _ ↦ he f
      _ = _ := by rw [Finset.sum_comm]; simp [fiberMoment]
  have hu : 0 ≤ exp t-1 := by linarith [Real.one_le_exp ht.le]
  have hr : (((n:ℝ) + (exp t-1))/(n:ℝ))^n ≤ exp (exp t-1) := by
    have hbase : (n+(exp t-1))/(n:ℝ) ≤ exp ((exp t-1)/n) := by
      rw [add_div, div_self hN.ne']
      linarith [Real.add_one_le_exp ((exp t-1)/n)]
    calc
      _ ≤ (exp ((exp t-1)/n))^n := pow_le_pow_left₀ (by positivity) hbase _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hExp : exp (t*expected n) ≤ exp (log n + (exp t-1)) := by
    rw [Real.exp_add, Real.exp_log hN]
    calc
      _ ≤ D⁻¹ * (n * ((n:ℝ)+(exp t-1))^n) := hj.trans (mul_le_mul_of_nonneg_left hupper (inv_pos.mpr hD).le)
      _ = n * (((n:ℝ)+(exp t-1))/n)^n := by rw [div_pow]; dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hN.le
  exact Real.exp_le_exp.mp hExp

end OMA.S_mo_293674

open Real Filter OMA.S_mo_293674 in
theorem OMA.solution : type_of% @OMA.S_mo_293674.main := by
  rintro ⟨L,hL,h⟩
  let t := 4/L
  have ht : 0 < t := by dsimp [t]; positivity
  have hnear := h.eventually (lt_mem_nhds (show L/2 < L by linarith))
  have hg : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hl,hn,hlg⟩ := (hnear.and ((eventually_gt_atTop 1).and
    (hg.eventually (eventually_gt_atTop (exp t-1))))).exists
  change L/2 < expected n / log n at hl
  have hlog : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have he := mul_lt_mul_of_pos_left ((lt_div_iff₀ hlog).mp hl) ht
  have e : t * (L/2 * log n) = 2 * log n := by dsimp [t]; field_simp; ring
  rw [e] at he
  have hb := logBound (n := n) (by omega) t ht
  change exp t-1 < log n at hlg
  linarith
