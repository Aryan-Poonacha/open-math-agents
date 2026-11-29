import OMAStatements.S_mo_127257
open OMA.S_mo_127257
namespace HodgeCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def graph (T : V →ₗ[ℝ] V) : Submodule ℝ (V × V) where
  carrier := {p | p.2 = T p.1}
  zero_mem' := (map_zero T).symm
  add_mem' := by rintro ⟨x,y⟩ ⟨z,w⟩ h k; exact (congrArg₂ (·+·) h k).trans (T.map_add x z).symm
  smul_mem' := by intro c p h; exact (congrArg (c • ·) h).trans (T.map_smul c p.1).symm

theorem graph_compl (J : ComplexStructure V) : IsCompl (graph (-J.val)) (graph J.val) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro ⟨x,y⟩ h1 h2
    change y = -(J.val x) at h1
    change y = J.val x at h2
    have hz : (2:ℝ) • y = 0 := by rw [two_smul]; nth_rw 1 [h1]; rw [h2,neg_add_cancel]
    have hy : y = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hx := J.property x
    rw [← h2, hy, map_zero] at hx
    exact Prod.ext (by simpa using hx) hy
  · rw [codisjoint_iff]
    apply top_unique
    rintro ⟨x,y⟩ _
    let a := (1/2:ℝ) • (x + J.val y)
    let b := (1/2:ℝ) • (x - J.val y)
    refine Submodule.mem_sup.mpr ⟨(a,-J.val a),rfl,(b,J.val b),rfl,?_⟩
    apply Prod.ext
    · change a+b=x; dsimp [a,b]; module
    · change -J.val a+J.val b=y
      simp only [a,b,map_smul,map_add,map_sub,J.property]
      module

def decomp (J : ComplexStructure V) : Hodge V := by
  refine ⟨⟨graph (-J.val),graph J.val⟩,graph_compl J,?_,?_,?_⟩
  · intro x y h
    change y = -J.val x at h
    change x = -J.val (-y)
    simp [h,J.property]
  · intro x y h
    change y = J.val x at h
    change x = J.val (-y)
    simp [h,J.property]
  · intro x y
    change y = -J.val x ↔ -y = J.val x
    constructor <;> intro h <;> simpa using congrArg Neg.neg h

def first (d : Hodge V) : d.val.1 →ₗ[ℝ] V := (LinearMap.fst ℝ V V).comp d.val.1.subtype

theorem only_zero (d : Hodge V) {y : V} (h : (0,y) ∈ d.val.1) : y = 0 := by
  have h' := (d.property.2.2.2 0 y).1 h
  have hq : (0,y) ∈ d.val.2 := by simpa using d.val.2.neg_mem h'
  have he := Submodule.disjoint_def.mp d.property.1.disjoint _ h hq
  exact congrArg Prod.snd he

theorem first_bij (d : Hodge V) : Function.Bijective (first d) := by
  constructor
  · apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨x,y⟩,h⟩ hx
    change x = 0 at hx
    subst x
    exact Subtype.ext (Prod.ext rfl (only_zero d h))
  · intro x
    have hh : (x,0) ∈ d.val.1 ⊔ d.val.2 := by rw [d.property.1.sup_eq_top]; trivial
    obtain ⟨⟨a,b⟩,ha,⟨c,w⟩,hc,he⟩ := Submodule.mem_sup.mp hh
    have hc' : (c,-w) ∈ d.val.1 := (d.property.2.2.2 _ _).2 (by simpa using hc)
    exact ⟨⟨(a,b)+(c,-w),d.val.1.add_mem ha hc'⟩,congrArg Prod.fst he⟩

noncomputable def fstEquiv (d : Hodge V) : d.val.1 ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (first d) (first_bij d)
noncomputable def tmap (d : Hodge V) : V →ₗ[ℝ] V :=
  -((LinearMap.snd ℝ V V).comp (d.val.1.subtype.comp (fstEquiv d).symm.toLinearMap))

theorem char (d : Hodge V) (x y : V) : (x,y) ∈ d.val.1 ↔ y = - tmap d x := by
  let z := (fstEquiv d).symm x
  have hz : z.val.1 = x := (fstEquiv d).apply_symm_apply x
  have he : -(tmap d x) = z.val.2 := neg_neg _
  rw [he]
  constructor
  · intro h
    have eq : (⟨(x,y),h⟩ : d.val.1) = z := (first_bij d).1 hz.symm
    exact congrArg (fun p : d.val.1 => p.val.2) eq
  · rintro rfl
    simpa [←hz] using z.property

noncomputable def complexOf (d : Hodge V) : ComplexStructure V := by
  refine ⟨tmap d,?_⟩
  intro x
  have h := d.property.2.1 x _ ((char d x _).2 rfl)
  have he := (char d _ _).1 h
  simpa using (congrArg Neg.neg he).symm

noncomputable def correspondence : ComplexStructure V ≃ Hodge V where
  toFun := decomp
  invFun := complexOf
  left_inv J := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := (char (decomp J) x (-J.val x)).1 (by rfl)
    exact (neg_inj.mp h).symm
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · ext p
      exact (char d p.1 p.2).symm
    · ext p
      change p.2 = tmap d p.1 ↔ p ∈ d.val.2
      have h := (d.property.2.2.2 p.1 (-p.2)).symm
      simpa only [neg_neg, char, neg_inj] using h.symm

end HodgeCoordinates

theorem OMA.solution : type_of% @OMA.S_mo_127257.main := by
  intro H _ _ _
  exact ⟨HodgeCoordinates.correspondence,fun _ _ _ => Iff.rfl⟩

