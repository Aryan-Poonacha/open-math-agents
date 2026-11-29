import OMAStatements.S_mo_325425

open Set Filter
open scoped Topology
namespace OMA.S_mo_325425

private theorem neighborhood {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {D : Set X} (hc : IsClosed D) {x : X} (hx : x ∉ D) :
    ∃ V : Set X, x ∈ V ∧ interior (closure V) = V ∧ V ⊆ Dᶜ := by
  obtain ⟨F, hF, closedF, sub⟩ := exists_mem_nhds_isClosed_subset (hc.isOpen_compl.mem_nhds hx)
  refine ⟨interior F, mem_interior_iff_mem_nhds.mpr hF, ?_, interior_subset.trans sub⟩
  exact subset_antisymm (interior_mono (closure_minimal interior_subset closedF))
    isOpen_interior.subset_interior_closure

private theorem denseIn {X : Type*} [TopologicalSpace X] {U V : Set X} (ho : IsOpen U)
    (he : IsNowhereDense (U \ V)) : U ⊆ closure V := by
  have hsub : U \ closure V ⊆ U \ V := fun _ hx => ⟨hx.1, fun h => hx.2 (subset_closure h)⟩
  have hd := he.mono hsub
  have hz := (ho.sdiff (isClosed_closure (s := V))).subset_interior_closure
  rw [show interior (closure (U \ closure V)) = ∅ from hd] at hz
  intro x hx
  by_contra h
  exact hz ⟨hx, h⟩

private theorem approximate {V : Set ℝ} (hV : MeasurableSet V) :
    ∃ O : Set ℝ, IsOpen O ∧ IsMeagre (V \ O) ∧ IsMeagre (O \ V) := by
  obtain ⟨O, ho, he⟩ := hV.residualEq_isOpen
  refine ⟨O, ho, ?_, ?_⟩
  · apply Filter.mem_of_superset he
    intro x heq hx
    exact hx.2 (Eq.mp heq hx.1)
  · apply Filter.mem_of_superset he
    intro x heq hx
    exact hx.2 (Eq.mpr heq hx.1)

private theorem ratMeagre : IsMeagre (range fun q : ℚ => (q : ℝ)) := by
  rw [← iUnion_singleton_eq_range]
  apply isMeagre_iUnion
  intro q
  exact (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton _)).isMeagre

private theorem ratHits {O : Set ℝ} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ y ∈ range (fun q : ℚ => (q : ℝ)), y ∈ O := by
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho hn
  exact ⟨q, ⟨q, rfl⟩, hq⟩

end OMA.S_mo_325425

open OMA.S_mo_325425 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325425.main) := by
  rintro ⟨t, hT, hreg, _, _, fine, borelV, hnd⟩
  let D := range (fun q : ℚ => (q : ℝ))
  have hD := ratMeagre
  have closedD := (hnd D).1 ((hnd D).2.mpr hD)
  have hr : @RegularSpace ℝ t := @CompletelyRegularSpace.instRegularSpace ℝ t hreg
  obtain ⟨V, hx, hV, hdis⟩ := @neighborhood ℝ t hr D closedD (Real.sqrt 2) irrational_sqrt_two
  have openV : t.IsOpen V := hV ▸ @isOpen_interior ℝ t (@closure ℝ t V)
  obtain ⟨O, ho, mVO, mOV⟩ := approximate (borelV V hV)
  have VO := @denseIn ℝ t V O openV ((hnd _).2.mpr mVO)
  have OV := @denseIn ℝ t O V (fine _ ho) ((hnd _).2.mpr mOV)
  have hOV : O ⊆ V := hV ▸ @interior_maximal ℝ t _ _ OV (fine _ ho)
  have hn : O.Nonempty := by
    by_contra! hn
    rw [hn, @closure_empty ℝ t] at VO
    exact VO hx
  obtain ⟨y, hyD, hyO⟩ := ratHits ho hn
  exact hdis (hOV hyO) hyD
