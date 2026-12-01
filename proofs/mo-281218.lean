import OMAStatements.S_mo_281218

open Polynomial Finsupp
open scoped TensorProduct

private abbrev B := Polynomial ℤ
private abbrev I := ℕ ⊕ ℕ
private abbrev V (R : Type) [Zero R] := I →₀ R
private noncomputable def ev : B →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) (1/2)
private noncomputable def A : Subring B := (Int.castRingHom ℚ).range.comap ev

private theorem unitsA (z : A) (hz : IsUnit (z:B)) : IsUnit z := by
  obtain ⟨a,ha,he⟩ := Polynomial.isUnit_iff.mp hz
  rcases Int.isUnit_iff.mp ha with rfl|rfl
  · have h : z = 1 := Subtype.ext (by simpa using he.symm)
    simp [h]
  · have h : z = -1 := Subtype.ext (by simpa using he.symm)
    simp [h]

private noncomputable def e {R : Type} [Semiring R] (i : I) : V R := single i 1
private noncomputable def col (off : Bool) (a b c d : B) : I → V B
  | .inl n => match off,n with
    | false,n => a • e (.inl n) + c • e (.inr n)
    | true,0 => e (.inl 0)
    | true,n+1 => b • e (.inr n) + d • e (.inl (n+1))
  | .inr n => if off then a • e (.inr n) + c • e (.inl (n+1))
              else b • e (.inl n) + d • e (.inr n)

private noncomputable def lay (off : Bool) (a b c d : B) : V B →ₗ[B] V B :=
  linearCombination B (col off a b c d)
private theorem layE (off : Bool) (a b c d : B) (i : I) :
    lay off a b c d (e i) = col off a b c d i := by simp [lay,e]
private noncomputable def fwd (o : Bool) := lay o 2 (2*X-1) (1-2*X) (2*X*(1-X))
private noncomputable def rev (o : Bool) := lay o (2*X*(1-X)) (1-2*X) (2*X-1) 2

private theorem invLay (o : Bool) :
    (rev o).comp (fwd o) = LinearMap.id ∧ (fwd o).comp (rev o) = LinearMap.id := by
  have hb (i : I) : (Finsupp.basisSingleOne (ι := I) (R := B)) i = e i := by simp [e]
  constructor <;> apply (Finsupp.basisSingleOne (ι := I) (R := B)).ext <;> intro i
  all_goals simp only [LinearMap.comp_apply,LinearMap.id_apply,hb]
  all_goals
    rcases i with n|n <;> cases n <;> cases o <;>
      simp only [fwd,rev,layE,col,Bool.false_eq_true,if_false,if_true,map_add,map_smul] <;> module

private theorem bijLay (o : Bool) : Function.Bijective (fwd o) := by
  have h₁ : Function.LeftInverse (rev o) (fwd o) := fun x => LinearMap.congr_fun (invLay o).1 x
  have h₂ : Function.RightInverse (rev o) (fwd o) := fun x => LinearMap.congr_fun (invLay o).2 x
  exact ⟨h₁.injective,h₂.surjective⟩

private noncomputable def M := (fwd true).comp (fwd false)

private theorem evalCol (i k : I) : ev ((M (e i)) k) =
    if i=k then (if i=Sum.inl 0 then 2 else 1) else 0 := by
  have hb (j : I) : ev ((e j : V B) k) = if j = k then 1 else 0 := by
    by_cases h : j=k <;> simp [e,Finsupp.single_apply,h]
  have hX : ev X = 1/2 := by simp [ev]
  rcases i with n|n <;> cases n <;>
    simp only [M,fwd,LinearMap.comp_apply,layE,col,Bool.false_eq_true,if_false,if_true,map_add,map_smul] <;>
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,
      map_ofNat,map_one,hX,hb] <;>
    norm_num <;> (split_ifs <;> norm_num <;> simp_all)

private theorem colMem (i k : I) : (M (e i)) k ∈ A := by
  change ∃ z : ℤ, (Int.castRingHom ℚ) z = ev ((M (e i)) k)
  rw [evalCol]
  split
  · split
    · exact ⟨2,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩

private noncomputable def restricted (i : I) : V A where
  toFun k := ⟨(M (e i)) k,colMem i k⟩
  support := (M (e i)).support
  mem_support_toFun k := by simp [Subtype.ext_iff]

private noncomputable def phi : V A →ₗ[A] V A := linearCombination A restricted

private noncomputable def basisA := Finsupp.basisSingleOne (ι := I) (R := A)
private noncomputable def reprB := (basisA.baseChange B).repr

private theorem commutes :
    reprB.toLinearMap.comp (phi.baseChange B) = M.comp reprB.toLinearMap := by
  apply (basisA.baseChange B).ext
  intro i
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.baseChange_apply,LinearMap.baseChange_tmul]
  have hrepr (x : V A) (k : I) : reprB (1 ⊗ₜ[A] x) k = (x k:B) := by
    rw [reprB,Module.Basis.baseChange_repr_tmul]
    change (x k:B)*1 = _
    rw [mul_one]
  have hr : reprB (1 ⊗ₜ[A] basisA i) = e i := by
    apply Finsupp.ext
    intro k
    rw [hrepr]
    by_cases h : i=k <;> simp [basisA,e,single_apply,h]
  rw [hr]
  ext k
  rw [hrepr]
  simp [phi,basisA]
  rfl

private theorem bijExt : Function.Bijective (phi.baseChange B) := by
  have hm : Function.Bijective M := (bijLay true).comp (bijLay false)
  have he : phi.baseChange B = reprB.symm.toLinearMap.comp (M.comp reprB.toLinearMap) := by
    apply LinearMap.ext
    intro x
    exact reprB.injective (by simpa using LinearMap.congr_fun commutes x)
  rw [he]
  exact reprB.symm.bijective.comp (hm.comp reprB.bijective)

private theorem nonBij : ¬ Function.Bijective phi := by
  intro h
  obtain ⟨x,hx⟩ := h.2 (e (.inl 0))
  let v := reprB (1 ⊗ₜ[A] x)
  have him : M v = e (.inl 0) := by
    have hh := LinearMap.congr_fun commutes (1 ⊗ₜ[A] x)
    change reprB ((phi.baseChange B) (1 ⊗ₜ[A] x)) = M v at hh
    rw [LinearMap.baseChange_tmul,hx] at hh
    rw [← hh]
    change (basisA.baseChange B).repr (1 ⊗ₜ[A] basisA (.inl 0)) = _
    rw [← Module.Basis.baseChange_apply,Module.Basis.repr_self]
    rfl
  have hfix : rev true (e (.inl 0)) = e (.inl 0) := by simp [rev,layE,col]
  have hv : v = rev false (e (.inl 0)) := by
    rw [← hfix,← him]
    exact ((LinearMap.congr_fun (invLay false).1 v).symm.trans
      (congrArg (rev false) (LinearMap.congr_fun (invLay true).1 (fwd false v)).symm))
  have he := congrArg (fun w : V B => ev (w (.inl 0))) hv
  have hxv : v (.inl 0) = ((x (.inl 0) : A):B) := by
    change (basisA.baseChange B).repr (1 ⊗ₜ[A] x) (.inl 0) = _
    rw [Module.Basis.baseChange_repr_tmul]
    change ((x (.inl 0):A):B)*1 = _
    rw [mul_one]
  rw [hxv] at he
  have hval : ev ((x (.inl 0):A):B) = 1/2 := by
    simp only [rev,layE,col] at he
    simp only [e,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply,if_pos rfl,if_neg Sum.inr_ne_inl] at he
    norm_num [ev] at he ⊢
    exact he
  obtain ⟨z,hz⟩ := (x (.inl 0)).property
  change (z:ℚ) = ev ((x (.inl 0):A):B) at hz
  rw [hval] at hz
  have htwo : (2:ℚ)*z = 1 := by linarith
  have hint : 2*z = (1:ℤ) := by exact_mod_cast htwo
  omega

theorem OMA.solution : type_of% @OMA.S_mo_281218.main := by
  exact ⟨B,inferInstance,A,unitsA,V A,inferInstance,inferInstance,inferInstance,phi,bijExt,nonBij⟩

