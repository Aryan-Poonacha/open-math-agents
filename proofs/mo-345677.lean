import OMAStatements.S_mo_345677

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace OMA.S_mo_345677

universe u v

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]

private noncomputable abbrev lowerDisk (V : A) : ShortComplex A :=
  ShortComplex.mk (0 : (0:A) ⟶ V) (𝟙 V) (by simp)

private noncomputable abbrev upperDisk (V : A) : ShortComplex A :=
  ShortComplex.mk (𝟙 V) (0 : V ⟶ (0:A)) (by simp)

private noncomputable def lowerSplit (V : A) : (lowerDisk V).Splitting where
  r := 0
  s := 𝟙 V
  f_r := (isZero_zero A).eq_of_src _ _
  s_g := by simp [lowerDisk]
  id := by simp [lowerDisk]

private noncomputable def upperSplit (V : A) : (upperDisk V).Splitting where
  r := 𝟙 V
  s := 0
  f_r := by simp [upperDisk]
  s_g := (isZero_zero A).eq_of_src _ _
  id := by simp [upperDisk]

private noncomputable abbrev bridge {V W : A} (a : V ⟶ W) : lowerDisk V ⟶ upperDisk W where
  τ₁ := 0
  τ₂ := a
  τ₃ := 0
  comm₁₂ := by simp [lowerDisk,upperDisk]
  comm₂₃ := by simp [lowerDisk,upperDisk]

private theorem zero_contracts {X Y : Three} (h : X.Splitting) (k : Y.Splitting) :
    Contracts (0 : X ⟶ Y) := ⟨h,k,by simp,by simp⟩

private theorem zero_id_component : 𝟙 (0 : Three) = 0 := (isZero_zero Three).eq_of_src _ _

private noncomputable def zeroSplit : (0 : Three).Splitting where
  r := 0
  s := 0
  f_r := by simp only [comp_zero]; exact (congrArg (fun f : (0 : Three) ⟶ 0 => f.τ₁) zero_id_component).symm
  s_g := by simp only [zero_comp]; exact (congrArg (fun f : (0 : Three) ⟶ 0 => f.τ₃) zero_id_component).symm
  id := by simp only [comp_zero,zero_comp,add_zero]; exact (congrArg (fun f : (0 : Three) ⟶ 0 => f.τ₂) zero_id_component).symm

end OMA.S_mo_345677

open OMA.S_mo_345677 in
theorem OMA.solution : type_of% @OMA.S_mo_345677.main := by
  let V := ModuleCat.of (ZMod 2) (ZMod 2)
  let a := bridge (𝟙 V)
  let u := bridge a
  refine ⟨_,_,u,⟨lowerSplit _⟩,⟨upperSplit _⟩,?_,?_,?_⟩
  · exact zero_contracts zeroSplit (upperSplit V)
  · exact zero_contracts (lowerSplit V) zeroSplit
  · rintro ⟨h,k,_,hn⟩
    change h.s ≫ 𝟙 V = 0 ≫ k.s at hn
    rw [Category.comp_id,zero_comp] at hn
    have hi := h.s_g
    change h.s ≫ 𝟙 V = 𝟙 V at hi
    rw [hn,zero_comp] at hi
    have contra := congrArg (fun f : V ⟶ V => f (1 : ZMod 2)) hi
    exact zero_ne_one (α := ZMod 2) contra
