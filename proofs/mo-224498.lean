import OMAStatements.S_mo_224498

namespace OMA.P_mo_224498

open OMA.S_mo_224498

theorem key {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [BaireSpace X]
    (E : ℕ → Set X) (hcl : ∀ n, IsClosed (E n)) (hcov : ⋃ n, E n = Set.univ) (e : ℕ → X)
    (hE : ∀ (n : ℕ) (x : X) (r : ℝ), x ∈ E n → x + r • e n ∈ E n → r = 0) : False := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨n, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  have hcont : Continuous fun r : ℝ => x0 + r • e n := by fun_prop
  have hopen : IsOpen ((fun r : ℝ => x0 + r • e n) ⁻¹' interior (E n)) :=
    isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun r : ℝ => x0 + r • e n) ⁻¹' interior (E n) := by
    simpa using hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hr : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h := hE n x0 (ε / 2) (interior_subset hx0) (interior_subset (hball hr))
  linarith

def E (n : ℕ) : Set finSeq := {x | ∀ i, n ≤ i → (x : ℕ → ℝ) i = 0}

def e (n : ℕ) : finSeq :=
  ⟨Pi.single n 1, n + 1, fun i hi => Pi.single_eq_of_ne (by omega) 1⟩

theorem hEcl0 (n : ℕ) : IsClosed (E n) := by
  simp only [E, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem hcov : ⋃ n, E n = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact x.2

theorem hE (n : ℕ) (x : finSeq) (r : ℝ) (hx : x ∈ E n) (hxr : x + r • e n ∈ E n) : r = 0 := by
  have h1 := hx n le_rfl
  have h2 := hxr n le_rfl
  simp [e, h1] at h2
  exact h2

theorem meas : MeasurableSet (finSeq : Set (ℕ → ℝ)) := by
  have h : (finSeq : Set (ℕ → ℝ)) = ⋃ n : ℕ, {x : ℕ → ℝ | ∀ i, n ≤ i → x i = 0} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rfl
  rw [h]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

end OMA.P_mo_224498

theorem OMA.solution : type_of% @OMA.S_mo_224498.main := by
  refine ⟨?_, ?_, ?_⟩
  · have e : OMA.S_mo_224498.coordTopology = instTopologicalSpaceSubtype := rfl
    rw [e]
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  · obtain ⟨t', hle, hpol, hcl, -⟩ := OMA.P_mo_224498.meas.isClopenable
    exact ⟨TopologicalSpace.induced Subtype.val t', induced_mono hle,
      @IsClosed.polishSpace (ℕ → ℝ) t' hpol _ hcl⟩
  · rintro ⟨s, hle, hpol, hadd, hsmul⟩
    have hbaire : @BaireSpace OMA.S_mo_224498.finSeq s := by
      let _ := s
      have := hpol
      infer_instance
    exact @OMA.P_mo_224498.key OMA.S_mo_224498.finSeq _ _ s hadd hsmul hbaire
      OMA.P_mo_224498.E (fun n => (OMA.P_mo_224498.hEcl0 n).mono hle) OMA.P_mo_224498.hcov
      OMA.P_mo_224498.e OMA.P_mo_224498.hE
