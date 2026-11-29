import OMAStatements.S_mo_439360
open OMA.S_mo_439360
open scoped CStarAlgebra

theorem trig_zero {B : Type*} [CStarAlgebra B] {a b c : B} (h : relations a b c) :
    a = 0 ∧ b = 0 := by
  obtain ⟨ha, _, hb, _, hab, hba, _, _⟩ := h
  have h1 : a*b+b*a = b := calc
    _ = a*(a*c-c*a)+(a*c-c*a)*a := by rw [hab]
    _ = (a*a)*c-c*(a*a) := by noncomm_ring
    _ = b := by rw [ha,hab]
  have h2 : -(a*b+b*a) = -a := calc
    _ = b*(b*c-c*b)+(b*c-c*b)*b := by rw [hba]; noncomm_ring
    _ = (b*b)*c-c*(b*b) := by noncomm_ring
    _ = -a := by rw [hb,hba]
  rw [h1] at h2
  have he := neg_injective h2
  rw [he] at hab hba ⊢
  have hn : a = -a := hab.symm.trans hba
  have hz : (2:ℂ) • a = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact hn
  exact ⟨(smul_eq_zero.mp hz).resolve_left (by norm_num), (smul_eq_zero.mp hz).resolve_left (by norm_num)⟩

theorem OMA.solution : type_of% @OMA.S_mo_439360.main := by
  classical
  let S : Set ℂ := Metric.closedBall 0 1 ∩ {w : ℂ | w.im = 0}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0:ℂ) 1).inter_right (isClosed_eq Complex.continuous_im continuous_const))
  let δ : C(S,ℂ) := (ContinuousMap.id ℂ).restrict S
  let z := Complex.I • δ
  have hδ : star δ = δ := by
    ext1 w
    exact Complex.conj_eq_iff_im.mpr w.2.2
  have hnorm : ‖δ‖ ≤ 1 := (δ.norm_le zero_le_one).mpr fun w => by
    simpa [δ, Metric.mem_closedBall, dist_zero_right] using w.2.1
  have hstar : star z = -z := by simp [z,star_smul,hδ, Complex.star_def]
  have hz : ‖z‖ ≤ 1 := by simpa [z,norm_smul] using hnorm
  refine ⟨C(S,ℂ), inferInstance, 0, 0, z, ?_, ?_⟩
  · exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,hstar,hz⟩
  · intro B iB a b c hr
    obtain ⟨rfl,rfl⟩ := trig_zero hr
    obtain ⟨_, _, _, _, _, _, hcs, hcn⟩ := hr
    let d := (-Complex.I) • c
    have hd : IsSelfAdjoint d := by
      change star ((-Complex.I) • c) = _
      simp [star_smul, hcs, d, Complex.star_def]
    have hdN : ‖d‖ ≤ 1 := by simpa [d,norm_smul] using hcn
    have hs : spectrum ℂ d ⊆ S := by
      intro w hw
      have hreal := hd.spectrumRestricts.rightInvOn hw
      change (w.re:ℂ) = w at hreal
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_closedBall] using (NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le d (spectrum_subset_quasispectrum ℂ d hw) hd.isStarNormal).trans hdN
      · simpa using (congrArg Complex.im hreal).symm
    let φ := cfcHomSuperset hd.isStarNormal hs
    have he : φ δ = d := cfcHomSuperset_id hd.isStarNormal hs
    have hφ : φ z = c := by simp [z, he, d, smul_smul, Complex.I_mul_I]
    refine ⟨φ, ⟨map_zero _, map_zero _, hφ⟩, ?_⟩
    intro ψ hψ
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id S ψ φ (map_continuous ψ) (cfcHomSuperset_continuous _ _)
    change ψ δ = φ δ
    have hz' : ψ z = φ z := hψ.2.2.trans hφ.symm
    change ψ (Complex.I • δ) = φ (Complex.I • δ) at hz'
    simpa only [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      congrArg (fun y : B => (-Complex.I) • y) hz'
