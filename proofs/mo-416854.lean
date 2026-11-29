import OMAStatements.S_mo_416854

open OMA.S_mo_416854
open MonoidAlgebra

namespace OMA.Mo416854

abbrev A := MonoidAlgebra ℚ ℕ

def character : ℕ →* ℚ where
  toFun n := if n=1 then 1 else 0
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m=1 <;> by_cases hn : n=1 <;> simp [hm,hn]

noncomputable def gamma : A →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ ℕ character

noncomputable def retract : A →ₐ[ℚ] A := (Algebra.ofId ℚ A).comp gamma

theorem sliced (a : A) : slice gamma.toLinearMap a = retract a := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    change slice gamma.toLinearMap (single m 1) = retract (single m 1)
    by_cases h : m=1
    · subst m
      simp [slice, retract, gamma, character, MonoidAlgebra.one_def]
    · simp [slice, retract, gamma, character, h]
  | add a b ha hb => simp [map_add,ha,hb]
  | smul r a ha => simp [map_smul,ha]

theorem g_retract (a : A) : gamma (retract a) = gamma a := by simp [retract,gamma,character]

noncomputable def D : A →ₗ[ℚ] A := LinearMap.id - retract.toLinearMap

theorem dval (a : A) : D a = a - retract a := rfl

theorem g_d : gamma.toLinearMap.comp D = 0 := by ext a; simp [dval, g_retract]

theorem d_nonzero : D ≠ 0 := by
  intro h
  have hh := LinearMap.congr_fun h (single 0 (1:ℚ) : A)
  simp [dval,retract,gamma,character] at hh

end OMA.Mo416854

open OMA.Mo416854

theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ,A,inferInstance,inferInstance,inferInstance,gamma.toLinearMap,D,?_,?_,?_,d_nonzero⟩
  · intro a
    rw [sliced]
    exact g_retract a
  · intro a b
    simp [dval,sliced,map_mul]
    noncomm_ring
  · intro a
    rw [sliced, g_d, dval, dval]
    simp [slice, retract,gamma,character]
