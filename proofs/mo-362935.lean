import OMAStatements.S_mo_362935

open Set Cardinal Filter MeasureTheory Topology
open scoped ENNReal Cardinal

private abbrev Index := (aleph.{0} 1).ord.ToType
private def rats : Set ℝ := range (fun q : ℚ => (q : ℝ))

private theorem smallBelow (i : Index) : (Iio i).Countable :=
  (countable_iff_lt_aleph_one _).2 (mk_Iio_toType_ord_lt i)

private theorem largeIndex : ¬ (univ : Set Index).Countable := by
  apply not_countable_univ_iff.mpr
  apply aleph0_lt_mk_iff.mp
  change ℵ₀ < #(aleph.{0} 1).ord.ToType
  rw [mk_ord_toType]
  exact aleph0_lt_aleph_one

private theorem bound {A : Set Index} (hA : A.Countable) : ∃ i, ∀ j ∈ A, j < i := by
  have h : (⋃ j ∈ A, Iic j).Countable := hA.biUnion (fun j _ => by
    rw [← Iio_insert]
    exact (smallBelow j).insert j)
  obtain ⟨i,hi⟩ := (ne_univ_iff_exists_notMem _).mp (fun he => largeIndex (he ▸ h))
  refine ⟨i,fun j hj => lt_of_not_ge fun hji => hi ?_⟩
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hji⟩⟩

private theorem envelope (A : Set ℝ) (hc : A.Countable) :
    ∃ H : Set ℝ, A ⊆ H ∧ IsGδ H ∧ volume H = 0 := by
  obtain ⟨ε,_,hε,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hopen (n : ℕ) := A.exists_isOpen_lt_of_lt (μ := volume) (ε n)
    ((hc.measure_zero volume).trans_lt (hε n).1)
  choose U hAU hU hlim using hopen
  refine ⟨⋂ n, U n, subset_iInter hAU, IsGδ.iInter_of_isOpen hU, le_antisymm ?_ bot_le⟩
  exact ge_of_tendsto' ht fun n => (measure_mono (iInter_subset U n)).trans (hlim n).le

private structure Stage where
  point : ℝ
  cover : Set ℝ
  gd : IsGδ cover
  null : volume cover = 0

private theorem nextStage (i : Index) (prev : Iio i → Stage) :
    ∃ z : Stage, rats ⊆ z.cover ∧ (∀ j, (prev j).point ∈ z.cover) ∧
      z.point ∉ z.cover ∧ ∀ j, z.point ∉ (prev j).cover := by
  haveI : Countable (Iio i) := smallBelow i
  obtain ⟨H,hA,hG,hN⟩ := envelope (rats ∪ range (fun j => (prev j).point))
    ((countable_range (fun q : ℚ => (q : ℝ))).union (countable_range _))
  have hn : volume (H ∪ ⋃ j, (prev j).cover) = 0 :=
    measure_union_null hN (measure_iUnion_null (fun j => (prev j).null))
  have ne : (H ∪ ⋃ j, (prev j).cover) ≠ Set.univ := by
    intro e
    rw [e, Real.volume_univ] at hn
    exact ENNReal.top_ne_zero hn
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem _).mp ne
  refine ⟨⟨x,H,hG,hN⟩, fun y hy => hA (Or.inl hy),
    fun j => hA (Or.inr ⟨j,rfl⟩), fun h => hx (Or.inl h), ?_⟩
  exact fun j h => hx (Or.inr (mem_iUnion.mpr ⟨j,h⟩))

private noncomputable def step (i : Index) (p : ∀ j : Index, j < i → Stage) : Stage :=
  (nextStage i (fun j => p j.1 j.2)).choose

private noncomputable def stages : Index → Stage := wellFounded_lt.fix step

private theorem properties (i : Index) :
    rats ⊆ (stages i).cover ∧ (∀ j : Iio i, (stages j).point ∈ (stages i).cover) ∧
      (stages i).point ∉ (stages i).cover ∧
        ∀ j : Iio i, (stages i).point ∉ (stages j).cover := by
  have e : stages i = step i (fun j _ => stages j) := wellFounded_lt.fix_eq step i
  have h := (nextStage i (fun j : Iio i => stages j)).choose_spec
  change rats ⊆ (step i (fun j _ => stages j)).cover ∧ _ at h
  rw [e]
  exact h

private theorem meagreCountable {T : Type*} [TopologicalSpace T] [T1Space T]
    (hp : ∀ x : T, ¬ IsOpen ({x} : Set T)) {D : Set T} (hc : D.Countable) : IsMeagre D := by
  rw [← biUnion_of_singleton D]
  apply isMeagre_biUnion hc
  intro x _
  haveI : NeBot (𝓝[≠] x) := neBot_iff.mpr (fun h => hp x ((isOpen_singleton_iff_punctured_nhds x).mpr h))
  apply IsNowhereDense.isMeagre
  rw [isClosed_singleton.isNowhereDense_iff, interior_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_362935.main := by
  classical
  intro claim
  let f : Index → ℝ := fun i => (stages i).point
  let X := rats ∪ range f
  have inj : Function.Injective f := by
    have distinct (i j : Index) (h : i < j) : f i ≠ f j := by
      intro he
      have hn := (properties j).2.2.1
      have hm : f i ∈ (stages j).cover := (properties j).2.1 ⟨i,h⟩
      rw [he] at hm
      exact hn hm
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (distinct _ _ hij h).elim
    · exact hij
    · exact (distinct _ _ hji h.symm).elim
  have hu : ¬ X.Countable := by
    intro h
    have hh : (f ⁻¹' X).Countable := h.preimage inj
    apply largeIndex (hh.mono ?_)
    exact fun i _ => Or.inr ⟨i,rfl⟩
  have hperf (x : X) : ¬ IsOpen ({x} : Set X) := by
    intro hh
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_singleton_iff.mp hh
    obtain ⟨q,hxq,hqx⟩ := exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hε)
    let y : X := ⟨(q:ℝ),Or.inl ⟨q,rfl⟩⟩
    have hd : dist y x < ε := by
      change |(q:ℝ) - (x:ℝ)| < ε
      rw [abs_of_pos (sub_pos.mpr hxq)]
      linarith
    exact hxq.ne (congrArg Subtype.val (he y hd)).symm
  obtain ⟨T,hTX,hperfT,_,hsecond⟩ := claim X hperf hu
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense T
  obtain ⟨i,hi⟩ := bound ((hDc.image (Subtype.val : T → ℝ)).preimage inj)
  let G := (Subtype.val : T → ℝ) ⁻¹' (stages i).cover
  have hd : D ⊆ G := by
    intro x hx
    rcases hTX x.property with hq | ⟨j,hj⟩
    · exact (properties i).1 hq
    · have hji : j < i := hi j ⟨x,hx,hj.symm⟩
      change (x : ℝ) ∈ (stages i).cover
      rw [← hj]
      exact (properties i).2.1 ⟨j,hji⟩
  have hs : G ⊆ (Subtype.val : T → ℝ) ⁻¹' (rats ∪ (f '' Iio i)) := by
    intro x hx
    rcases hTX x.property with hq | ⟨j,hj⟩
    · exact Or.inl hq
    · by_cases hji : j < i
      · exact Or.inr ⟨j,hji,hj⟩
      have hm : f j ∈ (stages i).cover := hj.symm ▸ hx
      rcases eq_or_lt_of_le (le_of_not_gt hji) with e | hij
      · subst j
        exact ((properties i).2.2.1 hm).elim
      · exact ((properties j).2.2.2 ⟨i,hij⟩ hm).elim
  have hc : G.Countable := (((countable_range (fun q : ℚ => (q : ℝ))).union
    ((smallBelow i).image f)).preimage Subtype.val_injective).mono hs
  have hGr := residual_of_dense_Gδ ((stages i).gd.preimage continuous_subtype_val) (hDd.mono hd)
  have hcompl : IsMeagre Gᶜ := by simpa only [IsMeagre, compl_compl] using hGr
  apply hsecond
  simpa using (meagreCountable hperfT hc).union hcompl
