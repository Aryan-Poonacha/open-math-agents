import OMAStatements.S_mo_403451
theorem OMA.solution : type_of% @OMA.S_mo_403451.main := by
  intro k _ _ P _ K _ _ j _ _ _ L _ _ _ _ θ hθ
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' k
  let f : k →+* L := (algebraMap K L).comp (j.comp (algebraMap k (RatFunc k)))
  let : Fact p.Prime := ⟨hprime⟩
  let : CharP L p := charP_of_injective_ringHom f.injective p
  refine ⟨fun w ↦ w ^ Fintype.card k, continuous_id.pow _, ?_,
    iterateFrobenius L p n, ?_, ?_⟩
  · intro x
    rw [hθ, map_pow]
    exact (map_pow UniformSpace.Completion.coeRingHom (algebraMap K L x) _).symm
  · intro z
    rw [iterateFrobenius_def, hcard]
  · intro z
    rw [iterateFrobenius_def, hcard]
    exact (map_pow UniformSpace.Completion.coeRingHom z _).symm
