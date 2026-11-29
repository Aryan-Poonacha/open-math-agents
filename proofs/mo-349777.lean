import OMAStatements.S_mo_349777

open Filter Topology

namespace OMA.P_mo_349777

open OMA.S_mo_349777

/-- The kernels of the counterexample, in dimension one. -/
noncomputable def Kn (n : ℕ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  Complex.exp (-(n : ℂ) * (1 + p.1 0 * (starRingEnd ℂ) (p.2 0)))

theorem conj_Kn (n : ℕ) (z w : Fin 1 → ℂ) :
    (starRingEnd ℂ) (Kn n (z, w)) = Complex.exp (-(n : ℂ) * (1 + (starRingEnd ℂ) (z 0) * w 0)) := by
  unfold Kn
  rw [← Complex.exp_conj]
  simp

theorem herm (n : ℕ) : HermitianSesqui Set.univ (Kn n) := by
  refine ⟨fun w _ => ?_, fun z _ => ?_, fun z _ w _ => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin 1 → ℂ =>
      Complex.exp (-(n : ℂ) * (1 + z 0 * (starRingEnd ℂ) (w 0)))) Set.univ
    refine Differentiable.differentiableOn ?_
    fun_prop
  · have h : (fun w : Fin 1 → ℂ => (starRingEnd ℂ) (Kn n (z, w)))
        = fun w => Complex.exp (-(n : ℂ) * (1 + (starRingEnd ℂ) (z 0) * w 0)) :=
      funext fun w => conj_Kn n z w
    rw [h]
    refine Differentiable.differentiableOn ?_
    fun_prop
  · rw [conj_Kn]
    unfold Kn
    rw [mul_comm ((starRingEnd ℂ) (z 0))]

theorem herm0 : HermitianSesqui (d := 1) Set.univ (fun _ => (0 : ℂ)) := by
  refine ⟨fun w _ => differentiableOn_const _, fun z _ => ?_, fun z _ w _ => by simp⟩
  simp only [map_zero]
  exact differentiableOn_const _

theorem diag_norm (n : ℕ) (z : Fin 1 → ℂ) : ‖Kn n (z, z)‖ ≤ Real.exp (-(n : ℝ)) := by
  unfold Kn
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (z 0 * (starRingEnd ℂ) (z 0)).re = Complex.normSq (z 0) := by
    rw [Complex.mul_conj]
    exact Complex.ofReal_re _
  have h2 : (-(n : ℂ) * (1 + z 0 * (starRingEnd ℂ) (z 0))).re
      = -(n : ℝ) * (1 + Complex.normSq (z 0)) := by
    rw [show (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.add_re, Complex.one_re, h1]
  rw [h2]
  have h3 := Complex.normSq_nonneg (z 0)
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end OMA.P_mo_349777

open OMA.P_mo_349777 OMA.S_mo_349777 in
theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  have hconn : IsConnected (Set.univ : Set (Fin 1 → ℂ)) := isConnected_univ
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := h 1 Set.univ isOpen_univ hconn Kn (fun _ => 0) herm herm0
    (fun C _ _ => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z _
      rw [dist_comm, dist_zero_right]
      exact lt_of_le_of_lt (diag_norm n z) hn)
    {((fun _ => 1), (fun _ => -1))} isCompact_singleton (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (1 / 2) (by norm_num)).exists
  have h1 := hn _ rfl
  have h2 : Kn n ((fun _ => 1), (fun _ => -1)) = 1 := by
    unfold Kn
    simp
  rw [h2, dist_comm, dist_zero_right, norm_one] at h1
  norm_num at h1
