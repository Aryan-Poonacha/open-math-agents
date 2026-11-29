import OMAStatements.S_mo_352659

namespace OMA.S_mo_352659.Example

inductive F where
  | z | e | w | t
  deriving DecidableEq

open F

instance : Fintype F := ⟨{z,e,w,t}, by intro x; cases x <;> decide⟩

instance : Zero F := ⟨z⟩
instance : One F := ⟨e⟩
instance : Neg F := ⟨id⟩
instance : Inv F := ⟨fun x => match x with | w => t | t => w | x => x⟩
instance : Add F := ⟨fun a b => match a,b with
  | z,x | x,z => x
  | e,e | w,w | t,t => z
  | e,w | w,e => t
  | e,t | t,e => w
  | w,t | t,w => e⟩
instance : Mul F := ⟨fun a b => match a,b with
  | z,_ | _,z => z
  | e,x | x,e => x
  | w,w => t
  | t,t => w
  | w,t | t,w => e⟩

instance : Field F := Field.ofMinimalAxioms F (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) rfl (by decide) ⟨z,e,by decide⟩

private def conjF : F ≃+* F where
  toFun x := x*x
  invFun x := x*x
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide
  map_mul' := by decide

private abbrev V := Fin 3 → F
private abbrev M := Matrix (Fin 3) (Fin 3) F
private def gram : M := !![1,1,t; 1,1,1; w,1,1]
private def gen : M := !![0,0,w; 1,0,0; 0,1,0]
private noncomputable def g : Matrix.GeneralLinearGroup (Fin 3) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero gen (by rw [Matrix.det_fin_three]; decide)

private def axis (i : Fin 3) : V := Pi.single i 1
private def block (i : Fin 3) := Submodule.span F ({axis i} : Set V)
private theorem basisVec (i : Fin 3) : axis i = (Pi.basisFun F (Fin 3)) i :=
  (Pi.basisFun_apply _ _ _).symm

private def orbitMatrix (v : V) : M :=
  Matrix.of fun i j => ![v,gen.mulVec v,gen.mulVec (gen.mulVec v)] j i

private theorem orbit_det (v : V) (hv : v ≠ 0) : (orbitMatrix v).det ≠ 0 := by
  have check : ∀ a b c : F, ![a,b,c] ≠ (0 : V) → (orbitMatrix ![a,b,c]).det ≠ 0 := by
    simp_rw [Matrix.det_fin_three]
    decide
  have h : ![v 0,v 1,v 2] = v := by ext i; fin_cases i <;> rfl
  simpa only [h] using check (v 0) (v 1) (v 2) (h ▸ hv)

private theorem irr (W : Submodule F V)
    (stable : ∀ h ∈ Subgroup.zpowers g, ∀ v ∈ W, (h.val.mulVec v) ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hn⟩ := W.ne_bot_iff.mp h
  have step (x : V) (hx : x ∈ W) : gen.mulVec x ∈ W :=
    stable g (Subgroup.mem_zpowers g) x hx
  have hcol : ∀ j, (orbitMatrix v).col j ∈ W := by
    intro j
    fin_cases j
    · exact hv
    · exact step v hv
    · exact step _ (step v hv)
  have hs : Function.Surjective (orbitMatrix v).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (orbit_det v hn)))
  apply top_unique
  rw [← LinearMap.range_eq_top.mpr (show Function.Surjective (orbitMatrix v).mulVecLin from hs),
    Matrix.range_mulVecLin]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hcol)

private theorem unitary (h : Matrix.GeneralLinearGroup (Fin 3) F) (hh : h ∈ Subgroup.zpowers g) :
    h.val.transpose * gram * conjF.toRingHom.mapMatrix h.val = gram := by
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hh)
  clear hh
  have base : gen.transpose * gram * conjF.toRingHom.mapMatrix gen = gram := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, Matrix.transpose_mul, map_mul]
    change ((g ^ n).val.transpose * gen.transpose) * gram *
      (conjF.toRingHom.mapMatrix gen * conjF.toRingHom.mapMatrix (g^n).val) = gram
    calc
      _ = (g^n).val.transpose * (gen.transpose * gram * conjF.toRingHom.mapMatrix gen) *
          conjF.toRingHom.mapMatrix (g^n).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [base]; exact ih

private theorem permutes (h : Matrix.GeneralLinearGroup (Fin 3) F) (hh : h ∈ Subgroup.zpowers g) :
    ∀ i, ∃ j, (block i).map h.val.mulVecLin = block j := by
  have step (i : Fin 3) : ∃ j, (block i).map gen.mulVecLin = block j := by
    have data : ∀ i : Fin 3, ∃ j : Fin 3, ∃ c : F, c ≠ 0 ∧ gen.mulVec (axis i) = c • axis j := by decide
    obtain ⟨j,c,hc,eq⟩ := data i
    refine ⟨j, ?_⟩
    simp only [block,Submodule.map_span,Set.image_singleton,Matrix.mulVecLin_apply,eq]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hh)
  clear hh
  induction n with
  | zero => intro i; exact ⟨i, by simp⟩
  | succ n ih =>
    intro i
    obtain ⟨j,hj⟩ := ih i
    obtain ⟨k,hk⟩ := step j
    refine ⟨k, ?_⟩
    rw [pow_succ',Units.val_mul,Matrix.mulVecLin_mul,Submodule.map_comp,hj]
    exact hk

end OMA.S_mo_352659.Example

open OMA.S_mo_352659 OMA.S_mo_352659.Example in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352659.main) := by
  intro assertion
  have internal : DirectSum.IsInternal block := by
    apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    have eqB : block = fun i => Submodule.span F ({Pi.basisFun F (Fin 3) i} : Set V) := by
      funext i
      rw [block,basisVec]
    rw [eqB]
    refine ⟨(Pi.basisFun F (Fin 3)).linearIndependent.iSupIndep_span_singleton, ?_⟩
    rw [← Submodule.span_range_eq_iSup, (Pi.basisFun F (Fin 3)).span_eq]
  have ax (i : Fin 3) : axis i ∈ block i := Submodule.subset_span (by rfl)
  have nd (i : Fin 3) (v : Fin 3 → F) (hv : v ∈ block i)
      (hh : ∀ w ∈ block i, form conjF gram v w = 0) : v = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have diag : ∀ (j : Fin 3) (r : F), form conjF gram (r • axis j) (axis j) = r := by decide
    have hz := hh _ (ax i)
    rw [diag] at hz
    simp [hz]
  have no := assertion F conjF (by decide) ⟨F.w,by decide⟩ 3 gram (by decide)
    (by rw [Matrix.det_fin_three]; decide) (Subgroup.zpowers g) unitary irr 3 block (by decide)
    (fun i hb => (Pi.basisFun F (Fin 3)).ne_zero i ((basisVec i).symm.trans (Submodule.span_singleton_eq_bot.mp hb)))
    internal permutes nd 0 1 (by decide) _ (ax 0) _ (ax 1)
  exact (by decide : form conjF gram (axis 0) (axis 1) ≠ 0) no
