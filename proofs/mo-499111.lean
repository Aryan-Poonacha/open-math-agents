import OMAStatements.S_mo_499111

open scoped commutatorElement
open OMA.S_mo_499111 Set

private abbrev GroupAut (A : Type) [AddCommGroup A] := A ≃ₗ[ℤ] A

private abbrev FieldK := RatFunc (ZMod 2)
private abbrev AmbientA := ℤ → FieldK
private noncomputable def variableT : FieldK := RatFunc.X
private noncomputable def coefficient : FieldK := (variableT - 1)⁻¹

private theorem tNonzero : variableT ≠ 0 := RatFunc.X_ne_zero

private theorem tPowDegree (n : ℕ) : (variableT^n).intDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ tNonzero) tNonzero, ih]
    simp [variableT]

private theorem tSubNonzero : variableT - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have h' := congrArg RatFunc.intDegree h
  simpa [variableT] using h'

private noncomputable def diagAut (v : ℤ → FieldK) (hv : ∀ j, v j ≠ 0) : (AmbientA ≃+ AmbientA) where
  toFun f j := v j * f j
  invFun f j := (v j)⁻¹ * f j
  left_inv f := by ext j; simp [← mul_assoc,hv]
  right_inv f := by ext j; simp [← mul_assoc,hv]
  map_add' f g := by ext j; exact mul_add _ _ _

private noncomputable def actX : GroupAut AmbientA :=
  (diagAut (fun j => coefficient * variableT^j)
    (fun j => mul_ne_zero (inv_ne_zero tSubNonzero) (zpow_ne_zero _ tNonzero))).toIntLinearEquiv

private def shiftAdd : (AmbientA ≃+ AmbientA) where
  toFun f j := f (j-1)
  invFun f j := f (j+1)
  left_inv f := by ext j; simp
  right_inv f := by ext j; simp
  map_add' _ _ := rfl

private noncomputable def actY : GroupAut AmbientA := shiftAdd.toIntLinearEquiv

private noncomputable def actZ : GroupAut AmbientA := (diagAut (fun _ => variableT) (fun _ => tNonzero)).toIntLinearEquiv

private theorem xyRelation : ⁅actX,actY⁆ = actZ := by
  have hh : actX * actY = actZ * actY * actX := by
    apply LinearEquiv.ext
    intro f
    funext j
    change coefficient * variableT^j * f (j-1) =
      variableT * (coefficient * variableT^(j-1) * f (j-1))
    rw [zpow_sub_one₀ tNonzero]
    field_simp [tNonzero]
  rw [commutatorElement_def, hh]
  simp [mul_assoc]

private theorem zxRelation : Commute actZ actX := by
  apply LinearEquiv.ext
  intro f
  funext j
  change variableT * (coefficient * variableT^j * f j) =
    coefficient * variableT^j * (variableT * f j)
  ring

private theorem zyRelation : Commute actZ actY := by rfl

private noncomputable def generators (i : Fin 2) : GroupAut AmbientA := if i = 0 then actX else actY

private noncomputable def actionAmbient : H →* GroupAut AmbientA :=
  PresentedGroup.toGroup (f := generators) (by
    intro r hr
    rcases hr with h | h
    · subst r
      simp [gx, gy, map_commutatorElement, generators, xyRelation,
        commutatorElement_eq_one_iff_commute.mpr zxRelation]
    · change r = ⁅⁅gx,gy⁆,gy⁆ at h
      subst r
      simp [gx, gy, map_commutatorElement, generators, xyRelation,
        commutatorElement_eq_one_iff_commute.mpr zyRelation])

private theorem imageZ : actionAmbient z = actZ := by
  simp [z,map_commutatorElement,actionAmbient,generators,xyRelation]

private theorem zCommutes (h : H) : Commute actZ (actionAmbient h) := by
  let C := (Subgroup.centralizer ({actZ} : Set (GroupAut AmbientA))).comap actionAmbient
  have hc (j : Fin 2) : PresentedGroup.of j ∈ C := by
    change actionAmbient (PresentedGroup.of j) ∈ Subgroup.centralizer {actZ}
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    fin_cases j <;> simp [actionAmbient,generators,zxRelation.eq,zyRelation.eq]
  exact (Subgroup.mem_centralizer_singleton_iff.mp (PresentedGroup.generated_by rels C hc h)).symm

private noncomputable def seed : AmbientA := fun j => if j = 0 then 1 else 0
private noncomputable def orbitSet : Set AmbientA := Set.range fun h => actionAmbient h seed
private noncomputable def orbitGroup : AddSubgroup AmbientA := AddSubgroup.closure orbitSet

private theorem orbitStable (h : H) :
    orbitGroup.map (actionAmbient h).toAddEquiv.toAddMonoidHom = orbitGroup := by
  rw [orbitGroup, AddMonoidHom.map_closure]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨h*k,by change actionAmbient (h*k) seed = _; rw [map_mul]; rfl⟩
  · rintro ⟨k,rfl⟩
    refine ⟨actionAmbient (h⁻¹*k) seed,⟨h⁻¹*k,rfl⟩,?_⟩
    change (actionAmbient h * actionAmbient (h⁻¹*k)) seed = actionAmbient k seed
    rw [← map_mul, mul_inv_cancel_left]

private noncomputable def restricted : H →* GroupAut orbitGroup where
  toFun h := (((actionAmbient h).toAddEquiv.addSubgroupMap orbitGroup).trans
    (AddEquiv.addSubgroupCongr (orbitStable h))).toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext; intro x; apply Subtype.ext
    change actionAmbient 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' h k := by
    apply LinearEquiv.ext; intro x; apply Subtype.ext
    change actionAmbient (h*k) x.val = (actionAmbient h * actionAmbient k) x.val
    rw [map_mul]

private theorem restrictApply (h : H) (x : orbitGroup) :
    (restricted h x).val = actionAmbient h x.val := rfl

private noncomputable def generatorA : orbitGroup :=
  ⟨seed, AddSubgroup.subset_closure ⟨1,by change actionAmbient 1 seed = seed; rw [map_one]; rfl⟩⟩

private theorem generatesA : AddSubgroup.closure (Set.range fun h => restricted h generatorA) = ⊤ := by
  have eqs : (Set.range fun h => restricted h generatorA) =
      (Subtype.val : orbitGroup → AmbientA) ⁻¹' orbitSet := by
    ext a
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,Subtype.ext hh⟩
  rw [eqs]
  exact AddSubgroup.closure_closure_coe_preimage

private theorem torsionA : IsAddTorsion orbitGroup := by
  intro a
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2, by decide, ?_⟩
  apply Subtype.ext
  funext j
  change (2:ℕ) • a.val j = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero FieldK 2, zero_mul]

private theorem infiniteZ : ¬ IsOfFinOrder (restricted z) := by
  intro hfin
  obtain ⟨k,hk,he⟩ := hfin.exists_pow_eq_one
  have power (m : ℕ) : ((restricted z ^ m) generatorA).val 0 = variableT ^ m := by
    induction m with
    | zero => simp; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      change (restricted z ((restricted z ^ m) generatorA)).val 0 = _
      rw [restrictApply,imageZ]
      change variableT * _ = _
      rw [ih]
  have hpow : variableT^k = 1 := by rw [← power, he]; rfl
  have dh := congrArg RatFunc.intDegree hpow
  rw [tPowDegree, RatFunc.intDegree_one] at dh
  omega

private theorem differenceOnSeed :
    restricted z (restricted (PresentedGroup.of 0) generatorA) -
        restricted (PresentedGroup.of 0) generatorA = generatorA := by
  apply Subtype.ext
  funext j
  change (actionAmbient z (actionAmbient (PresentedGroup.of 0) seed)) j -
    (actionAmbient (PresentedGroup.of 0) seed) j = seed j
  rw [imageZ]
  have hx : actionAmbient (PresentedGroup.of 0) = actX := by simp [actionAmbient,generators]
  rw [hx]
  change variableT * (coefficient * variableT^j * seed j) - coefficient * variableT^j * seed j = seed j
  by_cases hj : j = 0
  · subst j
    simp only [seed,if_true,zpow_zero,mul_one]
    unfold coefficient
    field_simp [tSubNonzero]
  · simp [seed,hj]

theorem OMA.solution : type_of% @OMA.S_mo_499111.main := by
  refine ⟨orbitGroup,inferInstance,restricted,torsionA,⟨generatorA,generatesA⟩,?_,infiniteZ,?_⟩
  · intro hfg
    letI : AddGroup.FG orbitGroup := hfg
    letI : Finite orbitGroup := AddCommGroup.finite_of_fg_isAddTorsion _ torsionA
    letI : Finite (GroupAut orbitGroup) := Finite.of_injective
      (fun e : GroupAut orbitGroup => (e : orbitGroup → orbitGroup)) DFunLike.coe_injective
    exact infiniteZ (isOfFinOrder_of_finite _)
  · have htop : AddSubgroup.closure (range fun b : orbitGroup => restricted z b - b) = ⊤ := by
      apply top_unique
      rw [← generatesA]
      apply AddSubgroup.closure_mono
      rintro _ ⟨h,rfl⟩
      let b := restricted (PresentedGroup.of 0) generatorA
      refine ⟨restricted h b,?_⟩
      have hc : restricted z (restricted h b) = restricted h (restricted z b) := by
        apply Subtype.ext
        change (actionAmbient z * actionAmbient h) b.val = (actionAmbient h * actionAmbient z) b.val
        rw [imageZ,(zCommutes h).eq]
      change restricted z (restricted h b) - restricted h b = restricted h generatorA
      rw [hc,← map_sub, show restricted z b - b = generatorA from differenceOnSeed]
    simp [htop]
