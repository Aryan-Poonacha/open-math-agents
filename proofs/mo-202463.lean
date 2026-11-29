import OMAStatements.S_mo_202463

open Set Filter Topology TopologicalSpace
open scoped Topology

private theorem residualSections {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {P : X × X → Prop} (hp : ∀ᵇ p, P p) : ∀ᵇ x, ∀ᵇ y, P (x,y) := by
  classical
  have sectionOpen (W : Set (X × X)) (ho : IsOpen W) (hd : Dense W) :
      ∀ᵇ x, ∀ᵇ y, (x,y) ∈ W := by
    haveI : Countable (countableBasis X) := countable_countableBasis X
    let proj := fun B : Set X => Prod.fst '' (W ∩ (univ ×ˢ B))
    have hB (B : countableBasis X) : proj B ∈ residual X := by
      apply residual_of_dense_open
      · exact isOpenMap_fst _ (ho.inter (isOpen_univ.prod (isOpen_of_mem_countableBasis B.2)))
      · rw [dense_iff_inter_open]
        intro U hU hn
        obtain ⟨⟨x,y⟩,hu,hw⟩ := hd.inter_open_nonempty (U ×ˢ (B:Set X)) (hU.prod (isOpen_of_mem_countableBasis B.2))
          (hn.prod (nonempty_of_mem_countableBasis B.2))
        exact ⟨x,hu.1,⟨(x,y),⟨hw,trivial,hu.2⟩,rfl⟩⟩
    filter_upwards [eventually_countable_forall.mpr hB] with x hx
    apply residual_of_dense_open (ho.preimage (continuous_const.prodMk continuous_id))
    apply (isBasis_countableBasis X).dense_iff.mpr
    intro B hB _
    obtain ⟨⟨a,b⟩,⟨hw,hU⟩,rfl⟩ := hx ⟨B,hB⟩
    exact ⟨b,hU.2,hw⟩
  obtain ⟨S,ho,hd,hc,hs⟩ := mem_residual_iff.mp hp
  haveI : Countable S := hc
  have hall := eventually_countable_forall.mpr (fun W : S => sectionOpen W (ho _ W.2) (hd _ W.2))
  filter_upwards [hall] with x hx
  filter_upwards [eventually_countable_forall.mpr hx] with y hy
  exact hs (fun W hW => hy ⟨W,hW⟩)

theorem OMA.solution : type_of% @OMA.S_mo_202463.main := by
  classical
  intro X _ _ I _ _ A hm hbp
  let U := ⋃ i, A i
  let R := fun (x y : X) => (∃ i, x ∈ A i) ∧ (∃ i, y ∈ A i) ∧
    ∀ j, y ∈ A j → ∃ i ≤ j, x ∈ A i
  let L := fun i => {x | ∃ j ≤ i, x ∈ A j}
  let D := {x | ∃ i, x ∈ A i ∧ IsMeagre (L i)}
  by_contra hU
  have hD : ¬IsMeagre D := by
    intro h
    have cover (i : I) : A i ⊆ D := by
      apply (wellFounded_lt (α := I)).induction i
      intro i ih
      have hl : IsMeagre (L i) := (h.union (hm i)).mono (by
        rintro x ⟨j,hj,hx⟩
        rcases lt_or_eq_of_le hj with hl | rfl
        · exact Or.inl (ih j hl hx)
        · exact Or.inr hx)
      exact fun x hx => ⟨i,hx,hl⟩
    exact hU (h.mono (iUnion_subset cover))
  have small {y : X} (hy : y ∈ D) : ∀ᵇ x, ¬ R x y := by
    obtain ⟨i,hi,hl⟩ := hy
    apply hl.mono
    exact fun x hx => hx.2.2 i hi
  have total {x y : X} (hx : x ∈ D) (hy : y ∈ D) : R x y ∨ R y x := by
    obtain ⟨i,hi,_⟩ := hx
    obtain ⟨j,hj,_⟩ := hy
    by_cases hh : ∀ j, y ∈ A j → ∃ i ≤ j, x ∈ A i
    · exact Or.inl ⟨⟨i,hi⟩,⟨j,hj⟩,hh⟩
    · push_neg at hh
      obtain ⟨l,hl,hn⟩ := hh
      exact Or.inr ⟨⟨j,hj⟩,⟨i,hi⟩,fun k hk => ⟨l,le_of_not_ge (fun h => hn k h hk),hl⟩⟩
  obtain ⟨O,hO,he⟩ := hbp.residualEq_isOpen
  have hp : ∀ᵇ z : X × X, R z.1 z.2 ↔ z ∈ O := eventuallyEq_set.mp he
  have horiz := residualSections hp
  have vert : ∀ᵇ y, ∀ᵇ x, R x y ↔ (x,y) ∈ O := by
    apply residualSections (P := fun z : X × X => R z.2 z.1 ↔ (z.2,z.1) ∈ O)
    exact (tendsto_residual_of_isOpenMap continuous_swap (Homeomorph.prodComm X X).isOpenMap).eventually hp
  have clear : ∀ᵇ y, y ∈ D → ∀ x : X, (x,y) ∉ O := by
    filter_upwards [vert] with y hy hDy
    have hme : IsMeagre {x : X | (x,y) ∈ O} := by
      filter_upwards [hy, small hDy] with x hxy hno
      exact fun hx => hno (hxy.mpr hx)
    exact fun x hx => (not_isMeagre_of_isOpen (hO.preimage (continuous_id.prodMk continuous_const)) ⟨x,hx⟩) hme
  have freq : ∃ᵇ x, x ∈ D := hD
  obtain ⟨x,hx,hh⟩ := (freq.and_eventually horiz).exists
  obtain ⟨y,hDy,heq,hno,hc⟩ := (freq.and_eventually (hh.and ((small hx).and clear))).exists
  exact (total hx hDy).elim (fun h => hc hDy x (heq.mp h)) hno
