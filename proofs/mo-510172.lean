import OMAStatements.S_mo_510172

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  refine ⟨t, inferInstance, inferInstance, ?_⟩
  have : WeaklyLocallyCompactSpace G := by
    constructor
    intro x
    rcases subsingleton_or_nontrivial G with hs | hn
    · exact ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩
    · obtain ⟨a, ha⟩ := exists_lt x
      obtain ⟨b, hb⟩ := exists_gt x
      exact ⟨Set.Icc a b, isCompact_Icc, Icc_mem_nhds ha hb⟩
  infer_instance
