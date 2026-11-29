import OMAStatements.S_mo_313039

open Module Cardinal TensorProduct WithConv
open scoped TensorProduct Cardinal

namespace OMA.S_mo_313039.Proof

noncomputable section

def V (k I : Type) [Field k] := Option I →₀ k
  deriving AddCommGroup, Module k
abbrev F (k I : Type) [Field k] := WithConv (Module.Dual k (V k I))

variable (k I : Type) [Field k]

def v (i : Option I) : V k I := Finsupp.single i 1

def delta : V k I →ₗ[k] V k I ⊗[k] V k I := Finsupp.lift _ k _ (fun
  | none => v k I none ⊗ₜ[k] v k I none
  | some i => v k I none ⊗ₜ[k] v k I (some i) + v k I (some i) ⊗ₜ[k] v k I none)

def eps : V k I →ₗ[k] k := Finsupp.lift k k _ (fun i ↦ i.elim 1 (fun _ ↦ 0))

theorem atBasis {M : Type} [AddCommGroup M] [Module k M] (f : Option I → M) (i : Option I) :
    Finsupp.lift M k _ f (Finsupp.single i 1) = f i := by simp

theorem delta0 : delta k I (v k I none) = v k I none ⊗ₜ[k] v k I none := atBasis k I _ _
theorem delta1 (i : I) : delta k I (v k I (some i)) =
    v k I none ⊗ₜ[k] v k I (some i) + v k I (some i) ⊗ₜ[k] v k I none := atBasis k I _ _
theorem eps0 : eps k I (v k I none) = 1 := atBasis k I _ _
theorem eps1 (i : I) : eps k I (v k I (some i)) = 0 := atBasis k I _ _

abbrev co : Coalgebra k (V k I) where
  comul := delta k I
  counit := eps k I
  coassoc := by
    apply (Finsupp.basisSingleOne (R := k) (ι := Option I)).ext
    intro i
    change TensorProduct.assoc k _ _ _ ((delta k I).rTensor _ (delta k I (v k I i))) =
      (delta k I).lTensor _ (delta k I (v k I i))
    cases i <;> simp [delta0,delta1,TensorProduct.tmul_add,TensorProduct.add_tmul,add_assoc]
  rTensor_counit_comp_comul := by
    apply (Finsupp.basisSingleOne (R := k) (ι := Option I)).ext
    intro i
    change (eps k I).rTensor _ (delta k I (v k I i)) = 1 ⊗ₜ[k] v k I i
    cases i <;> simp [delta0,delta1,eps0,eps1]
  lTensor_counit_comp_comul := by
    apply (Finsupp.basisSingleOne (R := k) (ι := Option I)).ext
    intro i
    change (eps k I).lTensor _ (delta k I (v k I i)) = v k I i ⊗ₜ[k] 1
    cases i <;> simp [delta0,delta1,eps0,eps1]

def coords : F k I ≃ₗ[k] k × (I → k) := (WithConv.linearEquiv k _).trans
  ((Finsupp.llift k k k (Option I)).symm.trans (LinearEquiv.piOptionEquivProd k))

theorem oneCoords : letI := co k I
    coords k I 1 = (1,0) := by
  let := co k I
  apply Prod.ext
  · exact eps0 k I
  · funext i; exact eps1 k I i

theorem mulCoords : letI := co k I
    ∀ f g : F k I, coords k I (f*g) = ((coords k I f).1*(coords k I g).1,
      (coords k I f).1 • (coords k I g).2 + (coords k I g).1 • (coords k I f).2) := by
  let := co k I
  intro f g
  apply Prod.ext
  · change (f*g).ofConv (v k I none) = f.ofConv _ * g.ofConv _
    rw [LinearMap.convMul_apply]
    change LinearMap.mul' k k ((TensorProduct.map f.ofConv g.ofConv) (delta k I (v k I none))) = _
    simp [delta0]
    rfl
  · funext i
    change (f*g).ofConv (v k I (some i)) = f.ofConv _ * g.ofConv _ + g.ofConv _ * f.ofConv _
    rw [LinearMap.convMul_apply]
    change LinearMap.mul' k k ((TensorProduct.map f.ofConv g.ofConv) (delta k I (v k I (some i)))) = _
    simp [delta1]
    change f.ofConv (v k I none)*g.ofConv (v k I (some i)) + f.ofConv (v k I (some i))*g.ofConv (v k I none) =
      f.ofConv (v k I none)*g.ofConv (v k I (some i)) + g.ofConv (v k I none)*f.ofConv (v k I (some i))
    ring

theorem dualEquiv (J : Type) (e : (I → k) ≃ₗ[k] (J → k)) :
    let := co k I
    let := co k J
    Nonempty (F k I ≃ₐ[k] F k J) := by
  let := co k I
  let := co k J
  let E := (LinearEquiv.refl k k).prodCongr e
  let l := (coords k I).trans (E.trans (coords k J).symm)
  have coord (f : F k I) : coords k J (l f) = E (coords k I f) := by simp [l]
  refine ⟨AlgEquiv.ofLinearEquiv l ?_ ?_⟩
  · apply (coords k J).injective
    rw [coord,oneCoords,oneCoords]
    simp [E]
  · intro f g
    apply (coords k J).injective
    rw [coord,mulCoords k I,mulCoords k J,coord,coord]
    simp [E,map_smul]

abbrev BigField := FractionRing (MvPolynomial (Set (Set ℕ)) ℚ)

theorem fieldSize : #BigField = 2^𝔠 := by
  change #(FractionRing _) = _
  rw [Cardinal.mk_fractionRing,MvPolynomial.cardinalMk_eq_max]
  have h : ℵ₀ ≤ (2:Cardinal.{0})^𝔠 := aleph0_le_continuum.trans (Cardinal.cantor _).le
  simp [Cardinal.mk_set, sup_eq_right.mpr h,sup_eq_left.mpr h]

theorem equalDualSize : Module.rank BigField (ℕ → BigField) = Module.rank BigField (Set ℕ → BigField) := by
  rw [rank_fun_infinite,rank_fun_infinite,Cardinal.mk_arrow,Cardinal.mk_arrow,fieldSize]
  simp [← Cardinal.power_mul]

theorem unequal : Module.rank BigField (V BigField ℕ) ≠ Module.rank BigField (V BigField (Set ℕ)) := by
  change Module.rank BigField (Option ℕ →₀ BigField) ≠ Module.rank BigField (Option (Set ℕ) →₀ BigField)
  simp only [rank_finsupp_self,Cardinal.lift_id,Cardinal.mk_option,Cardinal.mk_nat,Cardinal.mk_set]
  rw [Cardinal.two_power_aleph0]
  simpa using (Cardinal.aleph0_lt_continuum.trans_le (le_self_add : (𝔠 : Cardinal.{0}) ≤ 𝔠 + 1)).ne

end
end OMA.S_mo_313039.Proof

open OMA.S_mo_313039.Proof

theorem OMA.solution : type_of% @OMA.S_mo_313039.main := by
  let k := BigField
  refine ⟨k,inferInstance,ModuleCat.of k (V k ℕ),ModuleCat.of k (V k (Set ℕ)),
    co k ℕ,co k (Set ℕ),dualEquiv k ℕ (Set ℕ) (LinearEquiv.ofRankEq _ _ equalDualSize),?_⟩
  let : Coalgebra k (V k ℕ) := co k ℕ
  let : Coalgebra k (V k (Set ℕ)) := co k (Set ℕ)
  change IsEmpty (V k ℕ ≃ₗc[k] V k (Set ℕ))
  refine ⟨fun e ↦ unequal ?_⟩
  exact e.toLinearEquiv.rank_eq
