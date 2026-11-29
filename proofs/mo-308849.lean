import OMAStatements.S_mo_308849

open OMA.S_mo_308849 Set MeasureTheory
open scoped ENNReal Function

private theorem algebra_ring : IsSetRing {s | Alg s} :=
  ⟨Alg.basic isOpen_empty, fun {_ _} hs ht => Alg.union hs ht, fun {_ _} hs ht => Alg.diff hs ht⟩

private theorem generated_borel :
    (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom {s | Alg s} := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := Ω)]
    apply MeasurableSpace.generateFrom_le
    exact fun s hs => MeasurableSpace.measurableSet_generateFrom (Alg.basic hs)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    change Alg s at hs
    induction hs with
    | basic h => exact h.measurableSet
    | union _ _ h k => exact h.union k
    | diff _ _ h k => exact h.diff k

theorem OMA.solution : type_of% @OMA.S_mo_308849.main := by
  intro Q hprob hadd _hatom
  have hsub := isSigmaSubadditive_of_addContent_iUnion_eq_tsum algebra_ring (m := Q) hadd
  let μ := Q.measure algebra_ring.isSetSemiring generated_borel.le hsub
  have hm (s : Set Ω) (hs : Alg s) : μ s = Q s :=
    Q.measure_eq algebra_ring.isSetSemiring generated_borel hsub hs
  let : IsProbabilityMeasure μ := ⟨(hm univ (Alg.basic isOpen_univ)).trans hprob⟩
  let p₀ : Event → ℝ := fun s => μ.real s.1
  have hp₀ : p₀ ∈ extensions Q := by
    refine ⟨fun s => measureReal_nonneg, by simp [p₀], ?_, ?_⟩
    · intro s t hst
      exact measureReal_union hst t.2
    · intro s hs
      exact congrArg ENNReal.toReal (hm s hs)
  have he : extensions Q = {p₀} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hp₀)
    intro p hp
    obtain ⟨hn, hone, hdisj, hext⟩ := hp
    have mono (s t : Event) (hst : s.1 ⊆ t.1) : p s ≤ p t := by
      let d : Event := ⟨t.1 \ s.1, t.2.diff s.2⟩
      have h := hdisj s d disjoint_sdiff_right
      have hu : (⟨s.1 ∪ d.1, s.2.union d.2⟩ : Event) = t := Subtype.ext (Set.union_sdiff_cancel hst)
      rw [hu] at h
      linarith [hn d]
    -- Each open superset gives an upper bound; outer regularity takes their infimum.
    have upper (s : Event) : p s ≤ μ.real s.1 := by
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ s.1)).mp
      rw [s.1.measure_eq_iInf_isOpen μ]
      refine le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => ?_
      let t : Event := ⟨U,hU.measurableSet⟩
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ U)).mpr
      rw [hm U (Alg.basic hU)]
      exact (mono s t hsU).trans_eq (hext t (Alg.basic hU))
    change p = p₀
    funext s
    apply le_antisymm (upper s)
    let c : Event := ⟨s.1ᶜ,s.2.compl⟩
    have h := hdisj s c disjoint_compl_right
    have heq : (⟨s.1 ∪ c.1, s.2.union c.2⟩ : Event) = ⟨univ,MeasurableSet.univ⟩ :=
      Subtype.ext (union_compl_self s.1)
    rw [heq, hone] at h
    have hc := upper c
    change p c ≤ μ.real s.1ᶜ at hc
    have hsum := measureReal_add_measureReal_compl (μ := μ) s.2
    simp only [probReal_univ] at hsum
    change μ.real s.1 ≤ p s
    linarith
  rw [he, extremePoints_singleton, ncard_singleton]
