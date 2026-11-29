import OMAStatements.S_mo_201234

open AlgebraicGeometry CategoryTheory

private theorem failsForCover (K : Precoverage Scheme.{0}) (hK : Scheme.zariskiPrecoverage ≤ K) :
    ¬ (show MorphismProperty Scheme from @Surjective).IsLocalAtSource K := by
  intro h
  letI : IsZariskiLocalAtSource (show MorphismProperty Scheme from @Surjective) :=
    MorphismProperty.IsLocalAtSource.of_le hK
  let X := Spec (CommRingCat.of ℤ)
  have hsurj : Surjective (⊥ : X.Opens).ι := by
    simpa using (IsZariskiLocalAtSource.comp (P := (show MorphismProperty Scheme from @Surjective))
      (f := 𝟙 X) (by infer_instance) (⊥ : X.Opens).ι)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hm : x ∈ Set.range (⊥ : X.Opens).ι := hsurj.surj x
  rw [Scheme.Opens.range_ι] at hm
  exact hm

private theorem allFail (K : Precoverage Scheme.{0}) (h : K = Scheme.zariskiPrecoverage ∨
    K = Scheme.fppfPrecoverage ∨ K = Scheme.etalePrecoverage) :
    ¬ (show MorphismProperty Scheme from @Surjective).IsLocalAtSource K := by
  apply failsForCover
  rcases h with rfl | rfl | rfl
  · exact le_rfl
  · exact Scheme.zariskiPrecoverage_le_fppfPrecoverage
  · exact Scheme.precoverage_mono (fun _ _ _ _ => by infer_instance)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro H
  exact allFail _ (Or.inl rfl) (H _ (Or.inl rfl))
