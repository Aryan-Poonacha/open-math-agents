import OMAStatements.S_mo_346869

open MvPolynomial
open OMA.S_mo_346869
open scoped DualNumber

namespace OMA.Mo346869

noncomputable def tangent (j : Fin 2) : Fin 3 → DualNumber ℂ :=
  ![1, if j = 0 then ε else 0, if j = 1 then ε else 0]

noncomputable def constraints : Forms 3 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi (fun j => (TrivSqZeroExt.sndHom ℂ ℂ).comp
    ((aeval (tangent j)).toLinearMap.comp (homogeneousSubmodule (Fin 3) ℂ 3).subtype))

theorem constraints_apply (F : Forms 3 3) (j : Fin 2) :
    constraints F j = (aeval (tangent j) F.val).snd := rfl

noncomputable def mixed (j : Fin 2) : Forms 3 3 :=
  ⟨X 0 ^ 2 * X j.succ, (isHomogeneous_X_pow _ _).mul (isHomogeneous_X ℂ _)⟩

noncomputable def cube (j : Fin 3) : Forms 3 3 :=
  ⟨X j ^ 3, isHomogeneous_X_pow j 3⟩

theorem constraints_mixed (j k : Fin 2) :
    constraints (mixed j) k = if j = k then 1 else 0 := by
  rw [constraints_apply]
  fin_cases j <;> fin_cases k <;> norm_num [mixed, tangent, Matrix.cons_val] <;> rfl

theorem constraints_cube (j : Fin 3) : constraints (cube j) = 0 := by
  ext k
  rw [constraints_apply]
  fin_cases j <;> fin_cases k <;> norm_num [cube, tangent, Matrix.cons_val, pow_succ]

theorem constraints_onto : Function.Surjective constraints := by
  intro v
  refine ⟨v 0 • mixed 0 + v 1 • mixed 1, ?_⟩
  ext j
  fin_cases j <;> simp [constraints_mixed]

theorem linForm_jet (l : Fin 3 → ℂ) (j : Fin 2) :
    aeval (tangent j) (linForm l) = (⟨l 0, l j.succ⟩ : DualNumber ℂ) := by
  fin_cases j <;> ext <;>
    simp [linForm, tangent, Fin.sum_univ_succ, Matrix.cons_val, TrivSqZeroExt.algebraMap_eq_inl]

noncomputable def grad (L : Fin 2 → Fin 3 → ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  let a := L 0 0
  let b := L 1 0
  LinearMap.pi (fun j => if j = 0 then
    (3*a^2) • LinearMap.proj 0 + (2*a*b) • LinearMap.proj 1 + b^2 • LinearMap.proj 2
    else a^2 • LinearMap.proj 1 + (2*a*b) • LinearMap.proj 2 + (3*b^2) • LinearMap.proj 3)

theorem jet_eq (L : Fin 2 → Fin 3 → ℂ) (c : Fin 4 → ℂ) (j : Fin 2) :
    constraints (substitute L c) j =
      L 0 j.succ * grad L c 0 + L 1 j.succ * grad L c 1 := by
  rw [constraints_apply]
  have hc (a b : DualNumber ℂ) : (a^3).snd = 3*a.fst^2*a.snd ∧
      (a^2*b).snd = 2*a.fst*a.snd*b.fst + a.fst^2*b.snd ∧
      (a*b^2).snd = a.snd*b.fst^2 + 2*a.fst*b.fst*b.snd := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [pow_succ] <;> ring
  let a := aeval (tangent j) (linForm (L 0))
  let b := aeval (tangent j) (linForm (L 1))
  have h0 := hc a b
  have h1 := (hc b a).1
  simp [substitute, substitutedTerm, Fin.sum_univ_succ, grad, smul_eq_mul,
    ← show a = aeval (tangent j) (linForm (L 0)) from rfl,
    ← show b = aeval (tangent j) (linForm (L 1)) from rfl, h0.1, h0.2.1, h0.2.2, h1]
  simp [a, b, linForm_jet]
  ring

noncomputable def pencil (L : Fin 2 → Fin 3 → ℂ) :=
  (LinearMap.ker constraints).comap (substitute L)

theorem grad_le (L : Fin 2 → Fin 3 → ℂ) : LinearMap.ker (grad L) ≤ pencil L := by
  intro c hc
  change grad L c = 0 at hc
  change constraints (substitute L c) = 0
  ext j
  simp [jet_eq, hc]

theorem ker_eq {L : Fin 2 → Fin 3 → ℂ}
    (hr : Module.finrank ℂ (pencil L) = 2) : LinearMap.ker (grad L) = pencil L := by
  have h₁ := (grad L).finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range (grad L)).finrank_le
  have h₃ := Submodule.finrank_mono (grad_le L)
  simp only [Module.finrank_fin_fun] at h₁ h₂
  change Module.finrank ℂ (grad L).range + Module.finrank ℂ (grad L).ker = 4 at h₁
  change Module.finrank ℂ (grad L).range ≤ 2 at h₂
  apply Submodule.eq_of_le_of_finrank_eq (grad_le L)
  have arithmetic (r k p : ℕ) (a : p = 2) (b : k ≤ p) (c : r + k = 4) (d : r ≤ 2) : k = p := by omega
  exact arithmetic _ _ _ hr h₃ h₁ h₂

theorem commonPoint {L : Fin 2 → Fin 3 → ℂ} (hr : Module.finrank ℂ (pencil L) = 2) :
    ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ ∀ c ∈ pencil L, binaryValue c z = 0 := by
  refine ⟨fun j => L j 0, ?_, ?_⟩
  · intro hz
    have h0 : L 0 0 = 0 := congrFun hz 0
    have h1 : L 1 0 = 0 := congrFun hz 1
    have ht : LinearMap.ker (grad L) = ⊤ := by
      apply top_unique
      intro c _
      change grad L c = 0
      ext j
      fin_cases j <;> simp [grad, h0, h1]
    rw [← ker_eq hr, ht, finrank_top, Module.finrank_fin_fun] at hr
    norm_num at hr
  · intro c hc
    rw [← ker_eq hr] at hc
    change grad L c = 0 at hc
    have hx := congrFun hc 0
    have hy := congrFun hc 1
    simp [grad] at hx hy
    simp [binaryValue, Fin.sum_univ_succ]
    linear_combination (L 0 0 * hx + L 1 0 * hy) / 3

theorem grad_onto {L : Fin 2 → Fin 3 → ℂ} (ha : L 0 0 ≠ 0) :
    Function.Surjective (grad L) := by
  intro y
  let b := y 1 / L 0 0 ^ 2
  let a := (y 0 - 2 * L 0 0 * L 1 0 * b) / (3 * L 0 0 ^ 2)
  refine ⟨![a,b,0,0], ?_⟩
  ext j
  fin_cases j <;> simp [grad, a, b] <;> field_simp <;> ring

theorem dimension {L : Fin 2 → Fin 3 → ℂ} (ha : L 0 0 ≠ 0)
    (hdet : L 0 1 * L 1 2 - L 1 1 * L 0 2 ≠ 0) :
    Module.finrank ℂ (pencil L) = 2 := by
  have he : pencil L = LinearMap.ker (grad L) := by
    apply le_antisymm _ (grad_le L)
    intro c hc
    change constraints (substitute L c) = 0 at hc
    have e := congrFun hc 0
    have f := congrFun hc 1
    change constraints (substitute L c) 0 = 0 at e
    change constraints (substitute L c) 1 = 0 at f
    rw [jet_eq] at e f
    change L 0 1 * _ + L 1 1 * _ = 0 at e
    change L 0 2 * _ + L 1 2 * _ = 0 at f
    change grad L c = 0
    ext j
    fin_cases j
    · change grad L c 0 = 0
      apply (mul_eq_zero.mp _).resolve_left hdet
      linear_combination L 1 2 * e - L 1 1 * f
    · change grad L c 1 = 0
      apply (mul_eq_zero.mp _).resolve_left hdet
      linear_combination L 0 1 * f - L 0 2 * e
  have h := (grad L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (grad_onto ha), finrank_top] at h
  simp only [Module.finrank_fin_fun] at h
  change 2 + Module.finrank ℂ (grad L).ker = 4 at h
  rw [he]
  exact Nat.add_left_cancel (n := 2) h

end OMA.Mo346869

open OMA.Mo346869

theorem OMA.solution : type_of% @OMA.S_mo_346869.main := by
  refine ⟨3, 3, by decide, by decide, LinearMap.ker constraints, ?_, ?_, ?_, ?_⟩
  · simpa using (constraints.quotKerEquivOfSurjective constraints_onto).finrank_eq
  · intro x hx
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact ⟨cube j, constraints_cube j, by simpa [cube] using pow_ne_zero 3 hj⟩
  · let q : MvPolynomial (Fin 2 × Fin 3) ℂ :=
      X (0,0) * (X (0,1)*X (1,2) - X (1,1)*X (0,2))
    refine ⟨q, ?_, ?_⟩
    · let L : Fin 2 → Fin 3 → ℂ := ![![1,1,0], ![0,0,1]]
      refine ⟨L, ?_, by norm_num [q, L, Function.uncurry, Matrix.cons_val]; exact one_ne_zero⟩
      apply LinearIndependent.pair_iffₛ.mpr
      intro a b c d h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 2⟩
    · intro L _ h
      simp [q, Function.uncurry] at h
      exact dimension h.1 h.2
  · intro L _ h
    exact commonPoint h
