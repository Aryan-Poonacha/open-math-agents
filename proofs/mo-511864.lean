import OMAStatements.S_mo_511864

open scoped TensorProduct

namespace PicardExample

/-- Membership of zero and one in a subset of the two-element group. -/
structure Bits where
  even : Bool
  odd : Bool
  deriving DecidableEq, Fintype

instance : Zero Bits := ⟨⟨false,false⟩⟩
instance : One Bits := ⟨⟨true,false⟩⟩
instance : Add Bits := ⟨fun x y => ⟨x.even || y.even,x.odd || y.odd⟩⟩
instance : Mul Bits := ⟨fun x y =>
  ⟨(x.even && y.even) || (x.odd && y.odd), (x.even && y.odd) || (x.odd && y.even)⟩⟩
instance : CommSemiring Bits where
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  zero_add := by decide
  nsmul := nsmulRec
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide

def inside (x y : Bits) : Bool := (!x.even || y.even) && (!x.odd || y.odd)
def shift (t : Bool) (x : Bits) := if t then (⟨x.odd,x.even⟩ : Bits) else x
abbrev Ambient := Bits × Bits × Bits × Bits

def valid (t : Bool) (x : Ambient) : Prop :=
  inside x.1 x.2.2.1 ∧ inside x.2.1 x.2.2.1 ∧ inside x.1 x.2.2.2 ∧
    inside (shift t x.2.1) x.2.2.2

instance (t : Bool) (x : Ambient) : Decidable (valid t x) := by unfold valid; infer_instance

lemma inside_add : ∀ a b c d : Bits, inside a b → inside c d → inside (a+c) (b+d) := by decide
lemma inside_mul : ∀ a b c d : Bits, inside a b → inside c d → inside (a*c) (b*d) := by decide
lemma shift_add : ∀ (t : Bool) (x y : Bits), shift t (x+y) = shift t x + shift t y := by decide
lemma shift_mul : ∀ (s t : Bool) (x y : Bits), shift (s.xor t) (x*y) = shift s x * shift t y := by decide

lemma valid_add {t : Bool} {x y : Ambient} (hx : valid t x) (hy : valid t y) : valid t (x+y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hy
  refine ⟨inside_add _ _ _ _ h₁ k₁,inside_add _ _ _ _ h₂ k₂,inside_add _ _ _ _ h₃ k₃,?_⟩
  change inside (shift t (x.2.1+y.2.1)) (x.2.2.2+y.2.2.2)
  rw [shift_add]
  exact inside_add _ _ _ _ h₄ k₄

lemma valid_mul {s t : Bool} {x y : Ambient} (hx : valid s x) (hy : valid t y) :
    valid (s.xor t) (x*y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hy
  refine ⟨inside_mul _ _ _ _ h₁ k₁,inside_mul _ _ _ _ h₂ k₂,inside_mul _ _ _ _ h₃ k₃,?_⟩
  change inside (shift (s.xor t) (x.2.1*y.2.1)) (x.2.2.2*y.2.2.2)
  rw [shift_mul]
  exact inside_mul _ _ _ _ h₄ k₄

def ringPart : Subsemiring Ambient where
  carrier := {x | valid false x}
  zero_mem' := by decide
  one_mem' := by decide
  add_mem' := valid_add
  mul_mem' := fun hx hy => valid_mul (s := false) (t := false) hx hy

abbrev R := ↥ringPart

instance : Module R Ambient := Module.compHom _ ringPart.subtype

def modulePart : Submodule R Ambient where
  carrier := {x | valid true x}
  zero_mem' := by decide
  add_mem' := valid_add
  smul_mem' := fun r _ h => valid_mul (s := false) (t := true) r.property h

abbrev M := ↥modulePart

def times (x y : M) : R := ⟨x.val * y.val, valid_mul (s := true) (t := true) x.property y.property⟩

def dot : M →ₗ[R] M →ₗ[R] R where
  toFun x :=
    { toFun := times x
      map_add' := fun y z => Subtype.ext (mul_add x.val y.val z.val)
      map_smul' := fun r y => Subtype.ext (by
        change x.val * (r.val * y.val) = r.val * (x.val * y.val)
        ac_rfl) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul x.val y.val z.val)
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (mul_assoc r.val x.val z.val)

def u : M := ⟨(1,0,1,1), by change valid true _; decide⟩
def v : M := ⟨(0,1,1,⟨false,true⟩), by change valid true _; decide⟩
lemma unit_eq : times u u + times v v = 1 := Subtype.ext (by decide)

def productMap := TensorProduct.lift dot

def diagonal : R →ₗ[R] M ⊗[R] M :=
  LinearMap.toSpanSingleton R _ (u ⊗ₜ u + v ⊗ₜ v)

lemma balance (x y w : M) : times x y • (w ⊗ₜ[R] w) = x ⊗ₜ[R] (times w w • y) := by
  have h₁ : times x y • w = times y w • x := Subtype.ext (by
    change (x.val*y.val)*w.val = (y.val*w.val)*x.val
    ac_rfl)
  have h₂ : times y w • w = times w w • y := Subtype.ext (by
    change (y.val*w.val)*w.val = (w.val*w.val)*y.val
    ac_rfl)
  calc
    _ = (times x y • w) ⊗ₜ[R] w := TensorProduct.smul_tmul' ..
    _ = (times y w • x) ⊗ₜ[R] w := by rw [h₁]
    _ = x ⊗ₜ[R] (times y w • w) := TensorProduct.smul_tmul .. 
    _ = _ := by rw [h₂]

def inverseEquiv : M ⊗[R] M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap productMap diagonal
    (by
      apply LinearMap.ext
      intro r
      change productMap (r • (u ⊗ₜ[R] u + v ⊗ₜ[R] v)) = r
      rw [map_smul, map_add]
      change r * (times u u + times v v) = r
      rw [unit_eq,mul_one])
    (by
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add _ _ ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
      | tmul x y =>
        change times x y • (u ⊗ₜ[R] u + v ⊗ₜ[R] v) = x ⊗ₜ[R] y
        rw [smul_add, balance, balance, ← TensorProduct.tmul_add, ← add_smul, unit_eq, one_smul])

end PicardExample

open PicardExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) := by
  intro h
  letI : Fintype R := inferInstanceAs (Fintype {x : Ambient // valid false x})
  letI : Fintype M := inferInstanceAs (Fintype {x : Ambient // valid true x})
  have hR : Fintype.card R = 49 := by decide
  have hM : Fintype.card M = 47 := by decide
  have : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  have hf := (MaximalSpectrum.equivSubtype R).finite_iff.mpr inferInstance
  letI : Module.Invertible R M := Module.Invertible.left inverseEquiv
  haveI := h R hf
  have eq : CommRing.Pic.mk R M = 1 := Subsingleton.elim _ _
  obtain ⟨e⟩ := CommRing.Pic.mk_eq_one_iff.mp eq
  have := Fintype.card_congr e.toEquiv
  omega
