import OMAStatements.S_mo_311818

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  classical
  intro G L _ _ _ d _ ρ b _
  let S := Submodule.span ℂ (Set.image (fun p => b p) {p | p.1.1 = p.2.1})
  refine ⟨S.starProjection.toLinearMap, S.isSymmetricProjection_starProjection,
    S.range_starProjection, ?_⟩
  intro μ ν i j k l hμν
  apply (Submodule.starProjection_apply_eq_zero_iff (K := S)).2
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    apply b.orthonormal.inner_eq_zero
    rintro rfl
    exact hμν hp
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
  | smul a x _ hx => simp [inner_smul_left, hx]
