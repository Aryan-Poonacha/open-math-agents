import OMAStatements.S_mo_177223

open OMA.S_mo_177223 Set

private lemma variation_lsc {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]
    (U : Set K) : LowerSemicontinuous (fun L : Ball K 𝕜 => openVariation L U) := by
  let T := {g : C(K, 𝕜) // ‖g‖ ≤ 1 ∧ tsupport g ⊆ U}
  letI : Nonempty T := ⟨⟨0, by simp, by simp⟩⟩
  unfold openVariation
  apply lowerSemicontinuous_ciSup
  · intro L
    refine ⟨1, ?_⟩
    rintro _ ⟨g,rfl⟩
    exact (RCLike.re_le_norm _).trans ((L.property g.val).trans g.property.1)
  · intro g
    have h : Continuous (fun L : WeakDual 𝕜 C(K,𝕜) => L g.val) :=
      WeakDual.eval_continuous _
    exact (RCLike.continuous_re.comp (h.comp continuous_subtype_val)).lowerSemicontinuous

theorem OMA.solution : type_of% @OMA.S_mo_177223.main := by
  intro K 𝕜 _ _ _ _ F _ ε _
  letI : MeasurableSpace (Ball K 𝕜) := borel _
  letI : BorelSpace (Ball K 𝕜) := ⟨rfl⟩
  have hT := (variation_lsc (K := K) (𝕜 := 𝕜) univ).measurable
  have hS := (variation_lsc (K := K) (𝕜 := 𝕜) Fᶜ).measurable
  exact measurableSet_lt (hT.sub hS) measurable_const
