import OMAStatements.S_mo_67649

open OMA.S_mo_67649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67649.main) := by
  intro h
  let Q := LinearMap.range (Algebra.linearMap ℚ ℝ)
  obtain ⟨U,hcompl⟩ := Q.exists_isCompl
  have disj := Submodule.disjoint_def.mp hcompl.disjoint
  have h1Q : (1 : ℝ) ∈ Q := ⟨1, by simp⟩
  have h1U : (1 : ℝ) ∉ U := fun hu => one_ne_zero (disj 1 h1Q hu)
  have hv : IsVitali (U : Set ℝ) := by
    refine ⟨Q.toAddSubgroup, Set.countable_range ((↑) : ℚ → ℝ), Rat.denseRange_cast, ?_⟩
    intro x
    have ht : x ∈ Q ⊔ U := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨q,hq,u,hu,rfl⟩ := Submodule.mem_sup.mp ht
    refine ⟨u, ⟨hu, by simpa using hq⟩, ?_⟩
    rintro v ⟨hv,hqv⟩
    have hd : u-v ∈ Q := by
      simpa [add_sub_assoc] using Q.sub_mem hqv hq
    exact (sub_eq_zero.mp (disj (u-v) hd (U.sub_mem hu hv))).symm
  obtain ⟨H,_,_,rep⟩ := h U 1 hv
  let W := (U : Set ℝ) ∪ (fun x : ℝ => x+1) '' (U : Set ℝ)
  have hw1 : (1 : ℝ) ∈ W := Or.inr ⟨0,U.zero_mem,zero_add _⟩
  have avoid (v : ℝ) (hv : v ∈ U) (hd : 1-v ∈ H) : False := by
    have eq : (1 : ℝ) = v := (rep 1).unique
      ⟨hw1, by simp⟩ ⟨Or.inl hv, hd⟩
    exact h1U (eq ▸ hv)
  obtain ⟨w,hw,_⟩ := rep (1/2)
  obtain ⟨hw,hd⟩ := hw
  have hdouble := H.add_mem hd hd
  rcases hw with hu | ⟨u,hu,rfl⟩
  · apply avoid (w+w) (U.add_mem hu hu)
    convert hdouble using 1
    ring
  · apply avoid (-(u+u)) (U.neg_mem (U.add_mem hu hu))
    convert H.neg_mem hdouble using 1
    ring
