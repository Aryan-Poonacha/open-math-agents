import OMAStatements.S_mo_354183

namespace TranslationCochain
open OMA.S_mo_354183 Set

abbrev G := Multiplicative ℤ

instance : MulAction G ℝ where
  smul g x := (g.toAdd : ℝ) + x
  one_smul x := by change ((0 : ℤ) : ℝ) + x = x; simp
  mul_smul g h x := by change ((g.toAdd+h.toAdd : ℤ) : ℝ) + x = _; push_cast; exact add_assoc .. 
instance : ContinuousConstSMul G ℝ := ⟨fun _ => continuous_const.add continuous_id⟩

theorem free (g : G) (x : ℝ) (h : g • x = x) : g = 1 := by
  change (g.toAdd : ℝ) + x = x at h
  change g.toAdd = (0 : ℤ)
  exact_mod_cast (show (g.toAdd : ℝ) = 0 by linarith)

instance : ProperlyDiscontinuousSMul G ℝ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨a,ha⟩ := hK.bddBelow
    obtain ⟨b,hb⟩ := hK.bddAbove
    obtain ⟨u,hu⟩ := hL.bddBelow
    obtain ⟨v,hv⟩ := hL.bddAbove
    apply ((Set.finite_Icc ⌈u-b⌉ ⌊v-a⌋).image Multiplicative.ofAdd).subset
    rintro g ⟨_,⟨⟨x,hx,rfl⟩,hy⟩⟩
    refine ⟨g.toAdd,⟨Int.ceil_le.2 ?_,Int.le_floor.2 ?_⟩,rfl⟩
    · have h := hu hy
      change u ≤ (g.toAdd : ℝ) + x at h
      linarith [hb hx]
    · have h := hv hy
      change (g.toAdd : ℝ) + x ≤ v at h
      linarith [ha hx]

instance : CompactSpace (Quotient (MulAction.orbitRel G ℝ)) := by
  let p := Quotient.mk (MulAction.orbitRel G ℝ)
  have he : p '' Icc 0 1 = univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x⟩
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩, ?_⟩
    apply Quotient.sound
    apply MulAction.orbitRel_apply.2
    refine ⟨Multiplicative.ofAdd (-⌊x⌋), ?_⟩
    change ((-⌊x⌋ : ℤ) : ℝ) + x = Int.fract x
    rw [← Int.self_sub_floor,Int.cast_neg]
    ring
  rw [← isCompact_univ_iff, ← he]
  exact isCompact_Icc.image continuous_quotient_mk'

noncomputable def point (n : ℕ) : ℝ := n + ((n:ℝ)+2)⁻¹

theorem fract_point (n : ℕ) : Int.fract (point n) = ((n:ℝ)+2)⁻¹ := by
  rw [point,Int.fract_natCast_add,Int.fract_eq_self.2]
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

theorem finite_translates (x : ℝ) : {g : G | g • x ∈ range point}.Finite := by
  apply Set.Subsingleton.finite
  rintro g ⟨i,hi⟩ h ⟨j,hj⟩
  change point i = (g.toAdd : ℝ) + x at hi
  change point j = (h.toAdd : ℝ) + x at hj
  have e := (congrArg Int.fract hi).trans ((Int.fract_intCast_add _ _).trans
    ((Int.fract_intCast_add _ _).symm.trans (congrArg Int.fract hj).symm))
  rw [fract_point,fract_point,inv_inj,add_left_inj] at e
  have hij : i = j := by exact_mod_cast e
  subst j
  have hh := hi.symm.trans hj
  change g.toAdd = h.toAdd
  exact_mod_cast (add_right_cancel hh)

noncomputable def f (s : Simplex ℝ 0) : ℤ := by
  classical
  exact if s (stdSimplex.vertex 0) ∈ range point then 1 else 0

theorem support_f (s : Simplex ℝ 0) :
    {g : G | f (translate g s) ≠ 0}.Finite := by
  classical
  apply (finite_translates (s (stdSimplex.vertex 0))).subset
  intro g hg
  change (if g • s (stdSimplex.vertex 0) ∈ range point then (1:ℤ) else 0) ≠ 0 at hg
  by_contra h
  exact hg (if_neg h)

theorem chain_f (c : Simplex ℝ 0 →₀ ℤ) :
    {g : G | c.sum (fun s m => m * f (translate g s)) ≠ 0}.Finite := by
  classical
  refine (c.support.finite_toSet.biUnion fun s _ => support_f s).subset ?_
  intro g hg
  by_contra h
  apply hg
  refine Finset.sum_eq_zero fun s hs => ?_
  have hz : f (translate g s) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion₂.2 ⟨s,hs,hne⟩)
  change c s * f (translate g s) = 0
  rw [hz,mul_zero]

end TranslationCochain

open TranslationCochain OMA.S_mo_354183 Set in
theorem OMA.solution : type_of% @OMA.S_mo_354183.main := by
  intro all
  obtain ⟨K,hK,hvan⟩ := (all ℝ G free 0 f).1 chain_f
  obtain ⟨B,hB⟩ := hK.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt B
  let s : Simplex ℝ 0 := ContinuousMap.const _ (point n)
  have hd : Disjoint (Set.range s) K := by
    apply Set.disjoint_left.2
    rintro _ ⟨t,rfl⟩ ht
    have h := hB ht
    change point n ≤ B at h
    dsimp [point] at h
    linarith [show 0 < ((n:ℝ)+2)⁻¹ by positivity]
  have hv := hvan s hd
  have hm : s (stdSimplex.vertex 0) ∈ range point := ⟨n,rfl⟩
  simp [f,hm] at hv
