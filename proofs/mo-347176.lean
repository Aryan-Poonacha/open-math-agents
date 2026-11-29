import OMAStatements.S_mo_347176

open OMA.S_mo_347176
open scoped RealInnerProductSpace

private theorem pair_constraints (a b x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ (Submodule.span ℝ {a,b})ᗮ ↔ ⟪a,x⟫ = 0 ∧ ⟪b,x⟫ = 0 := by
  rw [Submodule.span_insert, ← Submodule.inf_orthogonal]
  exact and_congr Submodule.mem_orthogonal_singleton_iff_inner_right
    Submodule.mem_orthogonal_singleton_iff_inner_right

private theorem projection_constraints (i : Fin 4) (x : EuclideanSpace ℝ (Fin 6))
    (h : x ∈ (planes i)ᗮ) :
    ![x 0, x 2, x 4, x 0 + x 2 + x 4] i = 0 ∧
    ![x 1, x 3, x 5, x 1 + x 3 + x 5] i = 0 := by
  fin_cases i <;>
    simpa [planes, pair_constraints, PiLp.inner_apply, Fin.sum_univ_succ, add_assoc] using h

private theorem triple_zero (i j : Fin 4) (hij : i ≠ j) (a b c : ℝ)
    (hi : ![a,b,c,a+b+c] i = 0) (hj : ![a,b,c,a+b+c] j = 0)
    (hw : a + 2*b + 3*c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | norm_num at hi hj
      exact ⟨by linarith, by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  let r : EuclideanSpace ℝ (Fin 6) := !₂[1,0,2,0,3,0]
  let s : EuclideanSpace ℝ (Fin 6) := !₂[0,1,0,2,0,3]
  let W := Submodule.span ℝ {r,s}
  refine ⟨id, id, Wᗮ, differentiable_id, differentiable_id, ?_, ?_, ?_⟩
  · have hind : LinearIndependent ℝ ![r,s] := by
      apply linearIndependent_fin2.mpr
      constructor
      · intro h
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 1) h
        norm_num [s] at this
      · intro k h
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) h
        norm_num [r,s] at this
    have hW : Module.finrank ℝ W = 2 := by
      have he : Set.range ![r,s] = {r,s} := Matrix.range_cons_cons_empty r s ![]
      change Module.finrank ℝ (Submodule.span ℝ {r,s}) = 2
      rw [← he]
      exact finrank_span_eq_card hind
    have hd := W.finrank_add_finrank_orthogonal
    rw [hW, finrank_euclideanSpace_fin] at hd
    omega
  · intro i j hij
    rw [W.orthogonal_orthogonal]
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x hx
    rw [← Submodule.inf_orthogonal, ← Submodule.inf_orthogonal] at hx
    obtain ⟨hi, hj⟩ := hx.1
    have hr := projection_constraints i x hi
    have hs := projection_constraints j x hj
    have hn := (pair_constraints r s x).mp hx.2
    simp [r,s, PiLp.inner_apply, Fin.sum_univ_succ] at hn
    obtain ⟨h0,h2,h4⟩ := triple_zero i j hij _ _ _ hr.1 hs.1 (by linarith [hn.1])
    obtain ⟨h1,h3,h5⟩ := triple_zero i j hij _ _ _ hr.2 hs.2 (by linarith [hn.2])
    change x = 0
    ext k
    fin_cases k <;> assumption
  · intro z
    dsimp only
    intro h
    have hn := (pair_constraints r s _).mp h
    simp [r, s, PiLp.inner_apply, Fin.sum_univ_succ] at hn
    apply Complex.exp_ne_zero z
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith [hn.1, hn.2]
