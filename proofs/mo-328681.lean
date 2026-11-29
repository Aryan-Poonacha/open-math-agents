import OMAStatements.S_mo_328681

open TrivSqZeroExt Function

namespace OMA.Mo328681

universe u
abbrev K := ULift.{u} ℂ
abbrev A := DualNumber K.{u}

noncomputable def D : Derivation ℂ A.{u} A.{u} where
  toLinearMap := ((inrHom K K).comp (sndHom K K)).restrictScalars ℂ
  map_one_eq_zero' := by apply TrivSqZeroExt.ext <;> rfl
  leibniz' x y := by
    change inr (snd (x*y)) = x * inr (snd y) + y * inr (snd x)
    apply TrivSqZeroExt.ext <;> simp [mul_comm]

theorem fixed : ∀ k : ℕ, ((fun x : A.{u} => D x)^[k]) DualNumber.eps = DualNumber.eps :=
  iterate_fixed (f:=fun x : A => D x) rfl

theorem notNil : ¬ ∃ k : ℕ, ((fun x : A.{u} => D x)^[k]) DualNumber.eps = 0 := by
  rintro ⟨k,h⟩
  rw [fixed] at h
  have he := congrArg snd h
  exact one_ne_zero (α:=K) he

end OMA.Mo328681

open OMA.Mo328681

theorem OMA.solution : type_of% @OMA.S_mo_328681.main := by
  intro h
  apply notNil
  apply h A D DualNumber.eps
  intro φ _
  refine ⟨1,?_⟩
  rw [fixed]
  have hz := congrArg φ (DualNumber.eps_pow_two (R:=K))
  rw [map_pow,map_zero] at hz
  simpa only [sq_eq_zero_iff] using hz
