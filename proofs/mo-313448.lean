import OMAStatements.S_mo_313448

open OMA.S_mo_313448 Set Filter Topology

private abbrev H := AddCommGroup.torsion Torus

private def evalHomeo : Chars ≃ₜ H where
  toFun f := ⟨f.1 (), by simpa using H.neg_mem (f.2 () ())⟩
  invFun t := ⟨ContinuousMap.const Unit t.1, fun _ _ => by simpa using H.neg_mem t.2⟩
  left_inv f := by
    apply Subtype.ext
    ext u
    cases u
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_eval_const (F := C(Unit,Torus)) ()).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_const'.comp continuous_subtype_val

private theorem torsion_dense : Dense (H : Set Torus) := by
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have hd := (QuotientAddGroup.mk'_surjective _).denseRange.comp
    (Rat.denseRange_cast (𝕜 := ℝ)) (AddCircle.continuous_mk' (1:ℝ))
  apply Dense.mono _ hd
  rintro _ ⟨r,rfl⟩
  apply (AddCommGroup.mem_torsion _).2
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.2 ⟨r,by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  intro hc
  letI : LocallyCompactSpace H := evalHomeo.locallyCompactSpace_iff.mp hc
  obtain ⟨K,hK,hK0⟩ := exists_compact_mem_nhds (0:H)
  obtain ⟨U,hU,hsub⟩ := (mem_nhds_subtype (H:Set Torus) 0 K).1 hK0
  obtain ⟨V,hVU,hV,h0⟩ := mem_nhds_iff.1 hU
  have hclosed : IsClosed ((Subtype.val : H → Torus) '' K) :=
    (hK.image continuous_subtype_val).isClosed
  have hi : V ∩ (H : Set Torus) ⊆ (Subtype.val : H → Torus) '' K := by
    rintro t ⟨hv,ht⟩
    exact ⟨⟨t,ht⟩, hsub (hVU hv), rfl⟩
  have hVH : V ⊆ (H : Set Torus) := by
    intro t ht
    have hcl := hV.inter_closure (t := (H : Set Torus)) ⟨ht,torsion_dense t⟩
    obtain ⟨w,_,hw⟩ := (closure_minimal hi hclosed) hcl
    exact hw ▸ w.2
  have hop := H.isOpen_of_mem_nhds (mem_of_superset (hV.mem_nhds h0) hVH)
  have hall : (H : Set Torus) = univ := (H.isClosed_of_isOpen hop).closure_eq.symm.trans
    torsion_dense.closure_eq
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  have hs : (↑(Real.sqrt 2) : Torus) ∈ H := Set.eq_univ_iff_forall.mp hall _
  obtain ⟨r,hr⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp
    ((AddCommGroup.mem_torsion _).1 hs)
  exact irrational_sqrt_two ⟨r, by simpa using hr⟩
