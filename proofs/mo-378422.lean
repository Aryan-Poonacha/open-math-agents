import OMAStatements.S_mo_378422

open scoped ContinuousMapZero

/-- The C*-algebra structure of `ℂ × C₀`, where `C₀` is the algebra of continuous complex
functions on the unit interval that vanish at `0`. -/
noncomputable def OMA.alg378422 : NonUnitalCStarAlgebra (ℂ × C(unitInterval, ℂ)₀) where
  __ := (inferInstance : NonUnitalNormedRing (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : StarRing (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : CompleteSpace (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : CStarRing (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : NormedSpace ℂ (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : IsScalarTower ℂ (ℂ × C(unitInterval, ℂ)₀) (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : SMulCommClass ℂ (ℂ × C(unitInterval, ℂ)₀) (ℂ × C(unitInterval, ℂ)₀))
  __ := (inferInstance : StarModule ℂ (ℂ × C(unitInterval, ℂ)₀))

/-- An idempotent continuous function on the unit interval that vanishes at `0` is zero. -/
theorem OMA.idem378422 (g : C(unitInterval, ℂ)₀) (hg : g * g = g) : g = 0 := by
  have hpt : ∀ t, g t = 0 ∨ g t = 1 := by
    intro t
    have h : g t * g t = g t := by
      conv_rhs => rw [← hg]
      rfl
    have h' : g t * (g t - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcl : IsClopen {t : unitInterval | g t = 0} := by
    refine ⟨isClosed_eq (map_continuous g) continuous_const, ?_⟩
    rw [← isClosed_compl_iff]
    have hc : {t : unitInterval | g t = 0}ᶜ = {t | g t = 1} := by
      ext t
      constructor
      · intro h
        exact (hpt t).resolve_left h
      · intro h h0
        have h1 : g t = 1 := h
        have h2 : g t = 0 := h0
        rw [h1] at h2
        exact one_ne_zero h2
    rw [hc]
    exact isClosed_eq (map_continuous g) continuous_const
  have huniv := hcl.eq_univ ⟨0, map_zero g⟩
  ext t
  have ht : t ∈ {t : unitInterval | g t = 0} := by
    rw [huniv]
    trivial
  exact ht

/-- The function `t ↦ t`, a nonzero element of `C₀`. -/
noncomputable def OMA.elt378422 : C(unitInterval, ℂ)₀ :=
  ⟨⟨fun t => ((t : ℝ) : ℂ), by fun_prop⟩, by simp⟩

theorem OMA.proj378422 (p : ℂ × C(unitInterval, ℂ)₀) :
    (IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ ∀ a : ℂ × C(unitInterval, ℂ)₀, p * a = a ∧ a * p = a) ↔ p = (1, 0) := by
  constructor
  · rintro ⟨-, hpp, hp0, -⟩
    obtain ⟨c, g⟩ := p
    have h1 : c * c = c := congrArg Prod.fst hpp
    have h2 : g * g = g := congrArg Prod.snd hpp
    have hg := OMA.idem378422 g h2
    subst hg
    have h3 : c * (c - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h] at hp0
      exact absurd rfl hp0
    · rw [sub_eq_zero.mp h]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [IsSelfAdjoint]
      ext <;> simp
    · ext <;> simp
    · intro h
      have h1 := congrArg Prod.fst h
      simp at h1
    · intro h
      have h1 := congrArg Prod.snd (h (0, OMA.elt378422)).1
      have h2 : (0 : C(unitInterval, ℂ)₀) = OMA.elt378422 := by simpa using h1
      have h3 := congrArg (fun k : C(unitInterval, ℂ)₀ => k 1) h2
      simp [OMA.elt378422] at h3

theorem OMA.notIso378422 :
    ¬ ∃ f : NonUnitalStarAlgHom ℂ (ℂ × C(unitInterval, ℂ)₀) (Matrix (Fin 2) (Fin 2) ℂ),
      Function.Bijective f := by
  rintro ⟨f, -, hs⟩
  obtain ⟨a, ha⟩ := hs !![0, 1; 0, 0]
  obtain ⟨b, hb⟩ := hs !![0, 0; 1, 0]
  have h := congrArg f (mul_comm a b)
  rw [map_mul, map_mul, ha, hb] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨ℂ × C(unitInterval, ℂ)₀, OMA.alg378422, ?_⟩
  have hP : {p : ℂ × C(unitInterval, ℂ)₀ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ ∀ a : ℂ × C(unitInterval, ℂ)₀, p * a = a ∧ a * p = a} = {(1, 0)} := by
    ext p
    exact OMA.proj378422 p
  show (¬ ∃ f : NonUnitalStarAlgHom ℂ (ℂ × C(unitInterval, ℂ)₀) (Matrix (Fin 2) (Fin 2) ℂ),
      Function.Bijective f) ∧
    ({p : ℂ × C(unitInterval, ℂ)₀ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ ∀ a : ℂ × C(unitInterval, ℂ)₀, p * a = a ∧ a * p = a}).Nonempty ∧
    IsCompact {p : ℂ × C(unitInterval, ℂ)₀ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ ∀ a : ℂ × C(unitInterval, ℂ)₀, p * a = a ∧ a * p = a} ∧
    IsConnected {p : ℂ × C(unitInterval, ℂ)₀ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ ∀ a : ℂ × C(unitInterval, ℂ)₀, p * a = a ∧ a * p = a}
  rw [hP]
  exact ⟨OMA.notIso378422, Set.singleton_nonempty _, isCompact_singleton, isConnected_singleton⟩
