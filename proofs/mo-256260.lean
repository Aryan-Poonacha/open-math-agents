import OMAStatements.S_mo_256260

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_256260.main := by
  intro K Γ _ _ _ v
  have triangle (y x a : K) : v (y-a) ≤ max (v (y-x)) (v (x-a)) := by
    simpa using v.map_add (y-x) (x-a)
  apply le_antisymm <;> apply le_generateFrom_iff_subset_isOpen.mpr
  · rintro _ ⟨a,r,rfl⟩
    letI : TopologicalSpace K := generateFrom {U : Set K | ∃ (a : K) (r : Γˣ), U = {x : K | v (x-a) < (r:Γ)}}
    change IsOpen {x : K | v (x-a) ≤ (r:Γ)}
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨{y : K | v (y-x) < (r:Γ)},?_,isOpen_generateFrom_of_mem ⟨x,r,rfl⟩,?_⟩
    · intro y hy
      exact (triangle y x a).trans (max_le (le_of_lt hy) hx)
    · simpa using (Units.zero_lt r)
  · rintro _ ⟨a,r,rfl⟩
    letI : TopologicalSpace K := generateFrom {U : Set K | ∃ (a : K) (r : Γˣ), U = {x : K | v (x-a) ≤ (r:Γ)}}
    change IsOpen {x : K | v (x-a) < (r:Γ)}
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨s,hs⟩ := exists_lt r
    refine ⟨{y : K | v (y-x) ≤ (s:Γ)},?_,isOpen_generateFrom_of_mem ⟨x,s,rfl⟩,?_⟩
    · intro y hy
      exact (triangle y x a).trans_lt (max_lt (lt_of_le_of_lt hy (show (s:Γ)<r from hs)) hx)
    · simp
