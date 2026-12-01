import OMAStatements.S_mo_440632

open Set

private noncomputable def upperFold (z : Circle) : Circle :=
  if 0 ≤ (z : ℂ).im then z else z⁻¹

private theorem continuous_upperFold : Continuous upperFold := by
  unfold upperFold
  have him : Continuous (fun z : Circle => (z : ℂ).im) := Complex.continuous_im.comp continuous_subtype_val
  apply Continuous.if_le (continuous_id : Continuous (fun z : Circle => z))
    (continuous_inv : Continuous (fun z : Circle => z⁻¹)) continuous_const him
  intro z hz
  change 0 = (z : ℂ).im at hz
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  exact Complex.ext (by simp) (by simp [← hz])

private noncomputable def exampleMap : Circle ⊕ Circle → Circle := Sum.elim upperFold id

private theorem finiteFibers (s : Circle) : (exampleMap ⁻¹' {s}).Finite := by
  refine (Set.toFinite ({Sum.inl s, Sum.inl s⁻¹, Sum.inr s} : Set (Circle ⊕ Circle))).subset ?_
  rintro (z | z) h
  · change upperFold z = s at h
    unfold upperFold at h
    split at h
    · simp [h]
    · have hz : z = s⁻¹ := by rw [← h, inv_inv]
      simp [hz]
  · change z = s at h
    simp [h]

private theorem fold_not_surj : ¬ Function.Surjective upperFold := by
  let south : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  intro hs
  obtain ⟨z, hz⟩ := hs south
  have hpos : 0 ≤ ((upperFold z : Circle) : ℂ).im := by
    unfold upperFold
    split
    · assumption
    · rw [Circle.coe_inv_eq_conj, Complex.conj_im]
      linarith
  rw [hz] at hpos
  change 0 ≤ (-Complex.I).im at hpos
  norm_num at hpos

theorem OMA.solution : type_of% @OMA.S_mo_440632.main := by
  intro h
  have hc : Continuous exampleMap := continuous_upperFold.sumElim continuous_id
  have hs : Function.Surjective exampleMap := fun z => ⟨Sum.inr z, rfl⟩
  obtain ⟨_, Y, t, _, _, _, g, e, _, hgo, _, he, hcomp⟩ :=
    h 1 1 (Circle ⊕ Circle) Circle exampleMap hc hs hc.isClosedMap finiteFibers
  letI : TopologicalSpace Y := t
  have hopen : IsOpenMap upperFold := by
    have := (hgo.comp he.isOpenMap).comp (Topology.IsOpenEmbedding.inl (Y := Circle)).isOpenMap
    rw [hcomp] at this
    exact this
  have hcimage : IsClopen (Set.range upperFold) :=
    ⟨isCompact_range continuous_upperFold |>.isClosed, hopen.isOpen_range⟩
  exact fold_not_surj (Set.range_eq_univ.mp (hcimage.eq_univ (Set.range_nonempty _)))
