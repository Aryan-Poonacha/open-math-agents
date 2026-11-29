import OMAStatements.S_mo_123720

open Filter IsUltrametricDist
open scoped Topology

namespace PadicExp

theorem sum_norm_le_one {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (x a : K) (h : HasSum (fun n : ℕ => (n.factorial : K)⁻¹ * x^n) a) :
    ‖a‖ ≤ 1 := by
  let t (n : ℕ) := (n.factorial : K)⁻¹ * x^n
  change HasSum t a at h
  have hz := h.summable.tendsto_atTop_zero.norm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually_lt_const (by simp : ‖(0:K)‖ < 1))
  have ht (m : ℕ) : ‖t m‖ ≤ 1 := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [t]
    · let j := N+1
      have hj : N ≤ m*j := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left j hm)
      have hd : m.factorial^j ∣ (m*j).factorial := by
        simpa [mul_comm] using
          Nat.prod_factorial_dvd_factorial_sum (Finset.range j) (fun _ => m)
      obtain ⟨q,hq⟩ := hd
      have hp : (t m)^j = (q:K) * t (m*j) := by
        have hfac : ((m*j).factorial : K) = (m.factorial : K)^j * q := by exact_mod_cast hq
        have hn : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        have hn' : ((m*j).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        dsimp only [t]
        rw [mul_pow, inv_pow, ← pow_mul]
        field_simp
        rw [hfac]
        ring
      have hbound : ‖t m‖ ^ j < 1 := calc
        _ = ‖(q:K)‖ * ‖t (m*j)‖ := by rw [← norm_pow, hp, norm_mul]
        _ ≤ ‖t (m*j)‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K q)
        _ < 1 := hN _ hj
      by_contra! hlarge
      exact (not_lt_of_ge (one_le_pow₀ hlarge.le)) hbound
  apply le_of_tendsto h.tendsto_sum_nat.norm
  exact .of_forall fun _ => norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ht i)

end PadicExp

theorem OMA.solution : type_of% @OMA.S_mo_123720.main := by
  intro p hp hall
  obtain ⟨a,ha⟩ := NormedField.exists_lt_norm ℂ_[p] 1
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  let e : Matrix (Fin 1) (Fin 1) ℂ_[p] ≃+* ℂ_[p] := Matrix.uniqueRingEquiv
  let A := Units.map e.symm.toMonoidHom (Units.mk0 a ha0)
  obtain ⟨X,hX⟩ := hall 1 (by decide) A
  have he : Continuous e := by
    change Continuous (fun M : Matrix (Fin 1) (Fin 1) ℂ_[p] => M default default)
    fun_prop
  have hsum := hX.map e.toAddMonoidHom he
  have hm (k : ℕ) : e ((k.factorial : ℂ_[p])⁻¹ • X^k) =
      (k.factorial : ℂ_[p])⁻¹ * (e X)^k := by
    rw [← map_pow]
    rfl
  have hA : e (A : Matrix (Fin 1) (Fin 1) ℂ_[p]) = a := e.apply_symm_apply a
  have hs : HasSum (fun k : ℕ => (k.factorial : ℂ_[p])⁻¹ * (e X)^k) a := by
    change HasSum (fun k : ℕ => e ((k.factorial : ℂ_[p])⁻¹ • X^k)) (e A) at hsum
    simpa only [hm, hA] using hsum
  exact (not_le_of_gt ha) (PadicExp.sum_norm_le_one _ _ hs)
