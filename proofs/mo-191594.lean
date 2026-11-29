import OMAStatements.S_mo_191594

namespace OMA.P_mo_191594

open Topology

theorem piece {X : Type _} [TopologicalSpace X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] (A U W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    (hWU : W ⊆ U) (hT2 : T2Space ↥(U ∩ A)) (x : X) (hxA : x ∈ A) (hxW : x ∈ W) :
    ∃ L O : Set X, IsCompact L ∧ IsOpen O ∧ L = O ∩ A ∧ x ∈ L ∧ L ⊆ W := by
  obtain ⟨K0, hK0n, hK0W, hK0c⟩ := local_compact_nhds (hW.mem_nhds hxW)
  have hKc : IsCompact (K0 ∩ A) := hK0c.inter_right hA
  have hKsub : K0 ∩ A ⊆ U ∩ A := fun z hz => ⟨hWU (hK0W hz.1), hz.2⟩
  have : CompactSpace ↥(K0 ∩ A) := isCompact_iff_compactSpace.mp hKc
  have : T2Space ↥(K0 ∩ A) :=
    T2Space.of_injective_continuous (Set.inclusion_injective hKsub) (continuous_inclusion hKsub)
  have hxK : x ∈ K0 ∩ A := ⟨mem_of_mem_nhds hK0n, hxA⟩
  have hNo : IsOpen ((Subtype.val : ↥(K0 ∩ A) → X) ⁻¹' interior K0) :=
    isOpen_interior.preimage continuous_subtype_val
  obtain ⟨V, hVclopen, hxV, hVN⟩ := compact_exists_isClopen_in_isOpen hNo
    (x := (⟨x, hxK⟩ : ↥(K0 ∩ A))) (mem_interior_iff_mem_nhds.mpr hK0n)
  obtain ⟨O', hO', hO'V⟩ := isOpen_induced_iff.mp hVclopen.isOpen
  refine ⟨Subtype.val '' V, O' ∩ interior K0, ?_, hO'.inter isOpen_interior, ?_, ?_, ?_⟩
  · exact hVclopen.isClosed.isCompact.image continuous_subtype_val
  · ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨?_, hVN hv⟩, v.2.2⟩
      have : v ∈ Subtype.val ⁻¹' O' := by rw [hO'V]; exact hv
      exact this
    · rintro ⟨⟨hz1, hz2⟩, hz3⟩
      refine ⟨⟨z, interior_subset hz2, hz3⟩, ?_, rfl⟩
      rw [← hO'V]
      exact hz1
  · exact ⟨⟨x, hxK⟩, hxV, rfl⟩
  · rintro _ ⟨v, -, rfl⟩
    exact hK0W v.2.1

theorem helper (G X : Type _) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [TotallyDisconnectedSpace X]
    [T2Space (Quotient (MulAction.orbitRel G X))]
    (hAH : ∀ A : Set X, IsClosed A → A.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ A).Nonempty ∧ T2Space ↥(U ∩ A)) :
    TotallyDisconnectedSpace (Quotient (MulAction.orbitRel G X)) := by
  have hqo : IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have hqc : Continuous (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isOpenQuotientMap_quotientMk.continuous
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro z
  by_contra hne
  have hzC : z ∈ connectedComponent z := mem_connectedComponent
  have hCcl : IsClosed (connectedComponent z) := isClosed_connectedComponent
  have hAcl : IsClosed ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      connectedComponent z) := hCcl.preimage hqc
  have hAne : ((Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      connectedComponent z).Nonempty := by
    obtain ⟨x0, hx0⟩ := Quotient.mk_surjective z
    exact ⟨x0, by rw [Set.mem_preimage, hx0]; exact hzC⟩
  obtain ⟨U, hU, ⟨x, hxU, hxA⟩, hT2⟩ := hAH _ hAcl hAne
  -- a point of the component different from the image of `x`
  obtain ⟨y, hyC, hyx⟩ : ∃ y ∈ connectedComponent z,
      y ≠ Quotient.mk (MulAction.orbitRel G X) x := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      rw [hcon w hw, hcon z hzC]
    · rintro rfl
      exact hzC
  have hWo : IsOpen (U ∩ (Quotient.mk (MulAction.orbitRel G X)) ⁻¹' {y}ᶜ) :=
    hU.inter (isOpen_compl_singleton.preimage hqc)
  obtain ⟨L, O, hLc, hO, hLO, hxL, hLW⟩ := piece _ U _ hAcl hWo Set.inter_subset_left hT2 x hxA
    ⟨hxU, fun h => hyx (Set.mem_singleton_iff.mp h).symm⟩
  have hqLcl : IsClosed ((Quotient.mk (MulAction.orbitRel G X)) '' L) :=
    (hLc.image hqc).isClosed
  have hpre : IsPreconnected (connectedComponent z) := isPreconnected_connectedComponent
  have hxO : x ∈ O := by
    rw [hLO] at hxL
    exact hxL.1
  obtain ⟨c, hcC, ⟨o, hoO, rfl⟩, hcL⟩ := hpre
    ((Quotient.mk (MulAction.orbitRel G X)) '' O)
    (((Quotient.mk (MulAction.orbitRel G X)) '' L)ᶜ)
    (hqo O hO) hqLcl.isOpen_compl
    (fun w _ => by
      by_cases hw : w ∈ (Quotient.mk (MulAction.orbitRel G X)) '' L
      · obtain ⟨l, hl, rfl⟩ := hw
        rw [hLO] at hl
        exact Or.inl ⟨l, hl.1, rfl⟩
      · exact Or.inr hw)
    ⟨Quotient.mk (MulAction.orbitRel G X) x, hxA, ⟨x, hxO, rfl⟩⟩
    ⟨y, hyC, by
      rintro ⟨l, hl, hly⟩
      exact (hLW hl).2 (Set.mem_singleton_iff.mpr hly)⟩
  apply hcL
  refine ⟨o, ?_, rfl⟩
  rw [hLO]
  exact ⟨hoO, hcC⟩

end OMA.P_mo_191594

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ hAH
  exact OMA.P_mo_191594.helper G X hAH
