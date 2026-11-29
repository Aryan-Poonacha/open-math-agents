import OMAStatements.S_mo_319854

open CategoryTheory

namespace OMA.P_mo_319854

universe w

/-- The trace of `P` in `R`: the sum of the images of all linear maps from `P` to `R`. -/
def tr (R : Type w) [Ring R] (P : Type w) [AddCommGroup P] [Module R P] : Submodule R R :=
  ⨆ f : P →ₗ[R] R, LinearMap.range f

theorem one_mem_tr (R : Type w) [Ring R] (P : ModuleCat.{w} R) (hP : IsSeparator P) :
    (1 : R) ∈ tr R P := by
  have h := (isSeparator_def P).mp hP (ModuleCat.ofHom (tr R P).mkQ) 0 (fun h => by
    ext x
    have hx : h.hom x ∈ tr R P :=
      (le_iSup (fun f : P →ₗ[R] R => LinearMap.range f) h.hom) ⟨x, rfl⟩
    simpa using (Submodule.Quotient.mk_eq_zero (tr R P)).mpr hx)
  have h1 := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ tr R P) => φ.hom (1 : R)) h
  simp only [ModuleCat.hom_ofHom, Submodule.mkQ_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero (tr R P)).mp h1

theorem fin (R : Type w) [Ring R] (P : Type w) [AddCommGroup P] [Module R P]
    (hproj : Module.Projective R P) (hcomm : ∀ f g : Module.End R P, f * g = g * f)
    (h1 : (1 : R) ∈ tr R P) : Module.Finite R P := by
  obtain ⟨j, hj⟩ := Module.projective_def'.mp hproj
  have key : ∃ N : Submodule R P, N.FG ∧ ∀ x : P, (1 : R) • x ∈ N := by
    refine Submodule.iSup_induction (fun f : P →ₗ[R] R => LinearMap.range f)
      (motive := fun r => ∃ N : Submodule R P, N.FG ∧ ∀ x : P, r • x ∈ N) h1 ?_ ?_ ?_
    · rintro f _ ⟨p, rfl⟩
      obtain ⟨E, hEdef⟩ : ∃ E : Module.End R P, E = ∑ a ∈ (j p).support,
          (LinearMap.toSpanSingleton R P a) ∘ₗ (Finsupp.lapply a) ∘ₗ j := ⟨_, rfl⟩
      have hEapp : ∀ y, E y = ∑ a ∈ (j p).support, (j y) a • a := by
        intro y
        rw [hEdef]
        simp [LinearMap.sum_apply, LinearMap.toSpanSingleton_apply]
      have hEp : E p = p := by
        rw [hEapp]
        have h2 := congrArg (fun φ : P →ₗ[R] P => φ p) hj
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply,
          id] at h2
        exact h2
      refine ⟨Submodule.span R ((j p).support : Set P),
        Submodule.fg_span (Finset.finite_toSet _), fun x => ?_⟩
      have hc := congrArg (fun φ : Module.End R P => φ p)
        (hcomm E ((LinearMap.toSpanSingleton R P x) ∘ₗ f))
      simp only [Module.End.mul_apply, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply] at hc
      rw [hEp] at hc
      rw [← hc, hEapp]
      exact Submodule.sum_mem _ fun a ha =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr ha))
    · exact ⟨⊥, Submodule.fg_bot, fun x => by simp⟩
    · rintro r s ⟨N1, h1, h1'⟩ ⟨N2, h2, h2'⟩
      refine ⟨N1 ⊔ N2, h1.sup h2, fun x => ?_⟩
      rw [add_smul]
      exact Submodule.add_mem_sup (h1' x) (h2' x)
  obtain ⟨N, hN, hN'⟩ := key
  have htop : N = ⊤ := eq_top_iff.mpr fun x _ => by simpa using hN' x
  rw [htop] at hN
  exact Module.finite_def.mpr hN

end OMA.P_mo_319854

open OMA.P_mo_319854 in
theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  rintro R _ ⟨P, hproj, hsep, hcomm⟩
  exact ⟨P, fin R P hproj hcomm (one_mem_tr R P hsep), hproj, hsep, hcomm⟩
