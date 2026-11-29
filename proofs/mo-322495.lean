import OMAStatements.S_mo_322495

open OMA.S_mo_322495 in
theorem OMA.solution : type_of% @OMA.S_mo_322495.main := by
  intro hall
  let A := MvPolynomial (Fin 2) ℂ
  let _ : Algebra.Smooth ℂ A := { }
  have hd : ringKrullDim A = 2 := by
    simp [A, ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card]
  let f := LinearMap.inl A A A
  let g := LinearMap.snd A A A
  have hex : Function.Exact f g := by
    intro z
    change z.2 = 0 ↔ ∃ a : A, (a,0) = z
    constructor
    · intro hz; exact ⟨z.1, Prod.ext rfl hz.symm⟩
    · rintro ⟨a,rfl⟩; rfl
  let _ : Module (DualNumber ℂ) (A × A) := Module.compHom (A × A) (toA A)
  let _ : Module.Flat (DualNumber ℂ) (A × A) := hall A hd A (A × A) inferInstance f g
    (LinearMap.inl_injective ..) (fun z ↦ ⟨(0,z),rfl⟩) hex
  let v : A × A := (1,0)
  have act (r : DualNumber ℂ) (z : A × A) : r • z = (algebraMap ℂ A r.fst) • z := rfl
  have rel : ∑ _ : Unit, (DualNumber.eps : DualNumber ℂ) • v = 0 := by
    simp [act, DualNumber.fst_eps]
  obtain ⟨k,c,y,hy,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ (DualNumber.eps : DualNumber ℂ)) (x := fun _ ↦ v) rel
  have hz (j : Fin k) : (c () j).fst = 0 := by
    have h : (DualNumber.eps : DualNumber ℂ) * c () j = 0 := by simpa using hc j
    simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h
  have hv : v = 0 := by simpa [act,hz] using hy ()
  exact one_ne_zero (congrArg Prod.fst hv : (1:A) = 0)
