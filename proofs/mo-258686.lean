import OMAStatements.S_mo_258686

open OMA.S_mo_258686 Filter Set Topology

private noncomputable def flipAt (n : ℕ) : G := fun i => if i=n then -1 else 1

private theorem different (n : ℕ) : flipAt n ≠ 1 := by
  intro h
  have eq := congrFun h n
  exact Circle.neg_ne_self 1 (by simpa [flipAt] using eq)

private theorem in_every {U : Set G} (hU : IsOpen U) (h1 : (1:G) ∈ U) :
    ∃ n, flipAt n ∈ U := by
  have lim : Tendsto flipAt atTop (𝓝 (1:G)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [flipAt,hn.ne]
  have h : ∀ᶠ n in atTop, flipAt n ∈ U := lim (hU.mem_nhds h1)
  exact h.exists

theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro hd
    obtain ⟨n,hn⟩ := in_every (isOpen_discrete ({1} : Set G)) (mem_singleton 1)
    exact different n hn
  · rintro ⟨U,hU,h1,hu⟩
    obtain ⟨n,hn⟩ := in_every hU h1
    have hs : flipAt n ^ 2 = (1:G) := by
      funext i
      by_cases he : i=n <;> simp [Pi.pow_apply,flipAt,he,pow_two]
    obtain ⟨y,_,hy⟩ := hu 1 h1 2 (by decide)
    exact different n ((hy _ ⟨hn,hs⟩).trans (hy _ ⟨h1,one_pow _⟩).symm)
