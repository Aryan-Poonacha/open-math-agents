import OMAStatements.S_mo_378115

open OMA.S_mo_378115 CliffordAlgebra

private def splitExtension (G : Type) [Group G] : GroupExtension ℤˣ (ℤˣ × G) G where
  inl := MonoidHom.inl ℤˣ G
  rightHom := MonoidHom.snd ℤˣ G
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨c,g⟩
    change (∃ a : ℤˣ, (a, (1 : G)) = (c,g)) ↔ g = 1
    simp [eq_comm]
  rightHom_surjective := fun g => ⟨(1,g),rfl⟩

private theorem plane_root (q : QuadraticForm ℝ (ℝ × ℝ))
    (u v : ℝ × ℝ) (h : q.IsOrtho v u) (hs : q u = q v)
    (hu : q u = 1 ∨ q u = -1) :
    ∃ w ∈ pinElements q, w ^ 2 = -1 := by
  have hmem (x : ℝ × ℝ) (hx : q x = 1 ∨ q x = -1) : ι q x ∈ pinElements q :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩)
  refine ⟨ι q u * ι q v, (pinElements q).mul_mem (hmem u hu) (hmem v (hs ▸ hu)), ?_⟩
  calc
    (ι q u * ι q v) ^ 2 = ι q u * (ι q v * ι q u) * ι q v := by noncomm_ring
    _ = -(ι q u * ι q u) * (ι q v * ι q v) := by
      rw [ι_mul_ι_comm_of_isOrtho h]
      noncomm_ring
    _ = -1 := by
      rw [ι_sq_scalar, ι_sq_scalar, ← hs]
      rcases hu with hu | hu <;> simp [hu]

theorem OMA.solution : type_of% @OMA.S_mo_378115.main := by
  intro hall
  let sq : QuadraticForm ℝ ℝ := QuadraticMap.sq
  let Q := sq.prod sq
  let G := orthogonal Q
  let S := splitExtension G
  have hd : sq.PosDef := fun x hx => mul_self_pos.mpr hx
  have hc : S.inl.range ≤ Subgroup.center (ℤˣ × G) := by
    rintro _ ⟨c,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Prod.ext (mul_comm _ _) (by simp [S, splitExtension])
  obtain ⟨q,hq,j,hj,hc₁,hjrange,_⟩ :=
    hall (ℝ × ℝ) Q (Or.inl (hd.prod hd)) (ℤˣ × G) S hc
  let u : ℝ × ℝ := (1,0)
  let v : ℝ × ℝ := (0,1)
  have hh : q.IsOrtho v u ∧ q u = q v ∧ (q u = 1 ∨ q u = -1) := by
    rcases hq with rfl | rfl <;> norm_num [QuadraticMap.IsOrtho, Q, sq, u, v]
  obtain ⟨w,hw,hw2⟩ := plane_root q u v hh.1 hh.2.1 hh.2.2
  change w ∈ (pinElements q : Set (CliffordAlgebra q)) at hw
  rw [← hjrange] at hw
  obtain ⟨a,rfl⟩ := hw
  have ha : a ^ 2 = S.inl (-1) := hj (by simpa only [map_pow, hc₁] using hw2)
  have hbad : a.1 ^ 2 = (-1 : ℤˣ) := congrArg Prod.fst ha
  rw [Int.units_sq] at hbad
  exact (by decide : (1 : ℤˣ) ≠ -1) hbad
