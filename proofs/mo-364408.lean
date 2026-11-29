import OMAStatements.S_mo_364408

theorem OMA.solution : type_of% @OMA.S_mo_364408.main := by
  intro E _ _ _ G _ _ M _ _ ρ k b
  dsimp only
  let v : Fin k → M := ρ.invariants.subtype ∘ b
  have hind : LinearIndependent ℂ v :=
    b.linearIndependent.map' _ ρ.invariants.ker_subtype
  have hspan : Submodule.span ℂ (Set.range v) = ρ.invariants := by
    change Submodule.span ℂ (Set.range (ρ.invariants.subtype ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hsum := hspan
  rw [Submodule.span_range_eq_iSup] at hsum
  refine ⟨le_antisymm (sSup_le fun W hW => hW.1) ?_, hsum.symm,
    hind.iSupIndep_span_singleton⟩
  apply le_trans hsum.ge
  refine iSup_le fun i => le_sSup ?_
  exact ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b i).property),
    finrank_span_singleton (hind.ne_zero i)⟩
