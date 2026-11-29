import OMAStatements.S_mo_334839

open scoped TensorProduct
open DualNumber

namespace OMA.P_mo_334839

abbrev F := ZMod 2
abbrev A := DualNumber F
abbrev K := RatFunc F
abbrev B := K ⊗[F] A

/-- `s (a + b ε) = b`. -/
def s : A →ₗ[F] F := TrivSqZeroExt.sndHom F F

theorem s_apply (x : A) : s x = x.snd := rfl

theorem sq0 (c : K) : (c ⊗ₜ[F] (ε : A)) * (c ⊗ₜ[F] (ε : A)) = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero]

theorem comm (x y : B) : Commute x y := by
  unfold Commute SemiconjBy
  exact mul_comm x y

/-- The `F`-algebra map `A → K ⊗ A` sending `ε` to `c ⊗ ε`. -/
noncomputable def g (c : K) : A →ₐ[F] B :=
  DualNumber.lift ⟨(Algebra.ofId F B, c ⊗ₜ[F] (ε : A)), sq0 c, fun _ => comm _ _⟩

theorem g_eps (c : K) : g c ε = c ⊗ₜ[F] (ε : A) := by
  simp [g]

/-- The `K`-algebra endomorphism of `K ⊗ A` scaling `ε` by `c`. -/
noncomputable def psi (c : K) : B →ₐ[K] B :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (g c)
    (fun _ _ => comm _ _)

theorem psi_eps (c : K) : psi c ((1 : K) ⊗ₜ[F] (ε : A)) = c ⊗ₜ[F] (ε : A) := by
  unfold psi
  rw [Algebra.TensorProduct.lift_tmul, g_eps]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem psi_comp (c d : K) (h : c * d = 1) : (psi c).comp (psi d) = AlgHom.id K B := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply DualNumber.algHom_ext
    show psi c (psi d ((1 : K) ⊗ₜ[F] (ε : A))) = (1 : K) ⊗ₜ[F] (ε : A)
    rw [psi_eps]
    have h1 : d ⊗ₜ[F] (ε : A) = d • ((1 : K) ⊗ₜ[F] (ε : A)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, psi_eps, TensorProduct.smul_tmul', smul_eq_mul, mul_comm, h]

end OMA.P_mo_334839

open OMA.P_mo_334839 in
theorem OMA.solution : type_of% @OMA.S_mo_334839.main := by
  intro h
  have hX0 : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  have hX1 : (RatFunc.X : K) ≠ 1 := by
    intro e
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial F) K)] at e
    have e2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective F e)
    simp at e2
  have hfd : FiniteDimensional F A := inferInstanceAs (FiniteDimensional F (F × F))
  have key := h F A s
    (fun x hx => by
      have h1 := hx ε
      have h2 := hx 1
      rw [s_apply] at h1 h2
      refine TrivSqZeroExt.ext ?_ ?_
      · simpa using h1
      · simpa using h2)
    (fun y hy => by
      have h1 := hy ε
      have h2 := hy 1
      rw [s_apply] at h1 h2
      refine TrivSqZeroExt.ext ?_ ?_
      · simpa using h1
      · simpa using h2)
    (fun φ => by
      have hu : φ ε = ε := by
        have h1 : φ ε * φ ε = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
        have h2 : (φ ε).fst = 0 := by
          have h3 := congrArg TrivSqZeroExt.fst h1
          simpa using h3
        have h4 : φ ε ≠ 0 := by
          intro h0
          have h5 : (ε : A) = 0 := φ.injective (by rw [h0, map_zero])
          have h6 := congrArg TrivSqZeroExt.snd h5
          simp at h6
        have h7 : (φ ε).snd ≠ 0 := by
          intro h0
          exact h4 (TrivSqZeroExt.ext (by simpa using h2) (by simpa using h0))
        have h8 : ∀ a : F, a ≠ 0 → a = 1 := by decide
        exact TrivSqZeroExt.ext (by simpa using h2) (by simpa using h8 _ h7)
      have hid : (φ : A →ₐ[F] A) = AlgHom.id F A := DualNumber.algHom_ext (by simpa using hu)
      ext x
      show s (φ x) = s x
      have h9 := AlgHom.congr_fun hid x
      simp only [AlgEquiv.coe_toAlgHom, AlgHom.id_apply] at h9
      rw [h9])
    K (AlgEquiv.ofAlgHom (psi RatFunc.X) (psi (RatFunc.X)⁻¹)
      (psi_comp _ _ (mul_inv_cancel₀ hX0)) (psi_comp _ _ (inv_mul_cancel₀ hX0)))
  have h1 := congrArg (fun L : B →ₗ[K] K ⊗[F] F => TensorProduct.rid F K (L ((1 : K) ⊗ₜ[F] (ε : A)))) key
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.ofAlgHom_apply, psi_eps,
    LinearMap.baseChange_tmul, s_apply] at h1
  simp at h1
  exact hX1 h1
