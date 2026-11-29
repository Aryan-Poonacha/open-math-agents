import OMAStatements.S_mo_461691

open UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  intro V _ _ h
  have hc := Completion.continuous_coe V
  have hsurj : Function.Surjective ((↑) : V → Completion V) := by
    intro z
    by_contra hz
    have hz' : ∀ v : V, (v : Completion V) ≠ z := fun v hv => hz ⟨v, hv⟩
    have hr : 0 < ‖z‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hz' 0 (by rw [h0]; rfl)
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector ℝ z hr.ne'
    have hgz : g z = ‖z‖ := by simpa using hg2
    have hgle : ∀ x : Completion V, g x ≤ ‖x‖ := by
      intro x
      have h1 := g.le_opNorm x
      rw [hg1, one_mul, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    obtain ⟨K, hKdef⟩ : ∃ K : Set V,
        K = {v : V | ‖(v : Completion V) - z‖ / 2 ≤ g (v : Completion V) - ‖z‖} := ⟨_, rfl⟩
    have hmemK : ∀ v : V, v ∈ K ↔ ‖(v : Completion V) - z‖ / 2 ≤ g (v : Completion V) - ‖z‖ := by
      intro v
      rw [hKdef]
      rfl
    have hclosed : IsClosed K := by
      rw [hKdef]
      exact isClosed_le (((hc.sub continuous_const).norm).div_const 2)
        ((g.continuous.comp hc).sub continuous_const)
    have hconv : Convex ℝ K := by
      intro v hv w hw a b ha hb hab
      rw [hmemK] at hv hw ⊢
      rw [Completion.coe_add, Completion.coe_smul, Completion.coe_smul, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      have e : a • (v : Completion V) + b • (w : Completion V) - z =
          a • ((v : Completion V) - z) + b • ((w : Completion V) - z) := by
        calc a • (v : Completion V) + b • (w : Completion V) - z
            = a • (v : Completion V) + b • (w : Completion V) - (a + b) • z := by
              rw [hab, one_smul]
          _ = a • ((v : Completion V) - z) + b • ((w : Completion V) - z) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [e]
      have hn : ‖a • ((v : Completion V) - z) + b • ((w : Completion V) - z)‖ ≤
          a * ‖(v : Completion V) - z‖ + b * ‖(w : Completion V) - z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h1 := mul_le_mul_of_nonneg_left hv ha
      have h2 := mul_le_mul_of_nonneg_left hw hb
      have h3 : a * ‖z‖ + b * ‖z‖ = ‖z‖ := by rw [← add_mul, hab, one_mul]
      linarith
    have hstep3 : ∀ v : V, v ∈ K → ‖z‖ < ‖v‖ := by
      intro v hv
      rw [hmemK] at hv
      have hpos : 0 < ‖(v : Completion V) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz' v))
      have h1 := hgle (v : Completion V)
      rw [Completion.norm_coe] at h1
      linarith
    have hstep4 : ∀ b : ℝ, ‖z‖ < b → ∃ v : V, v ∈ K ∧ ‖v‖ < b := by
      intro b hb
      obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (b - ‖z‖) / (2 * ‖z‖) := ⟨_, rfl⟩
      have ht : 0 < t := by
        rw [htdef]
        exact div_pos (sub_pos.mpr hb) (by positivity)
      have htr : t * ‖z‖ = (b - ‖z‖) / 2 := by
        rw [htdef]
        field_simp
      have hw1 : ‖(1 + t) • z‖ = ‖z‖ + t * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        ring
      have hw2 : (1 + t) • z - z = t • z := by
        rw [add_smul, one_smul, add_sub_cancel_left]
      have hw3 : g ((1 + t) • z) = ‖z‖ + t * ‖z‖ := by
        rw [map_smul, smul_eq_mul, hgz]
        ring
      have hU : IsOpen {x : Completion V | ‖x‖ < b ∧ ‖x - z‖ / 2 < g x - ‖z‖} :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (((continuous_id.sub continuous_const).norm).div_const 2)
            (g.continuous.sub continuous_const))
      have hwU : (1 + t) • z ∈ {x : Completion V | ‖x‖ < b ∧ ‖x - z‖ / 2 < g x - ‖z‖} := by
        refine ⟨?_, ?_⟩
        · rw [hw1]
          linarith
        · rw [hw2, norm_smul, Real.norm_of_nonneg ht.le, hw3]
          linarith
      obtain ⟨v, hv⟩ := Completion.denseRange_coe.exists_mem_open hU ⟨_, hwU⟩
      refine ⟨v, (hmemK v).mpr hv.2.le, ?_⟩
      rw [← Completion.norm_coe]
      exact hv.1
    obtain ⟨v0, hv0, -⟩ := hstep4 (‖z‖ + 1) (by linarith)
    obtain ⟨m, ⟨hmK, hmin⟩, -⟩ := h K ⟨v0, hv0⟩ hconv hclosed
    obtain ⟨v, hvK, hvlt⟩ := hstep4 ‖m‖ (hstep3 m hmK)
    linarith [hmin v hvK]
  exact ((Completion.isUniformInducing_coe V).completeSpace_congr hsurj).mpr inferInstance
