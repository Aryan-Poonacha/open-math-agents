import OMAStatements.S_mo_368831
open Polynomial
namespace RankDrop
abbrev A := MvPolynomial (Fin 3) ℂ
abbrev B := MvPolynomial (Fin 2) ℂ
abbrev D := Polynomial B
noncomputable def xx (i : Fin 3) : A := MvPolynomial.X i
noncomputable def uv (i : Fin 2) : B := MvPolynomial.X i
noncomputable def F : Fin 2 → A := ![xx 0, xx 0 * xx 1 + xx 2 ^ 2]
noncomputable def φ : B →ₐ[ℂ] A := MvPolynomial.aeval F
noncomputable def P : Polynomial D := X ^ 2 - C (C (uv 1) - C (uv 0) * X)
abbrev T := AdjoinRoot P
noncomputable def ofB : B →+* T := (AdjoinRoot.of P).comp C
noncomputable def v : Fin 3 → T := ![ofB (uv 0), AdjoinRoot.of P X, AdjoinRoot.root P]
noncomputable def back : A →+* T := MvPolynomial.eval₂Hom (ofB.comp MvPolynomial.C) v
noncomputable def evalD : D →+* A := Polynomial.eval₂RingHom φ.toRingHom (xx 1)

lemma eval_rel : P.eval₂ evalD (xx 2) = 0 := by
  simp [P, evalD, φ, F, uv, Polynomial.eval₂_pow]

noncomputable def toA : T →+* A := AdjoinRoot.lift evalD (xx 2) eval_rel

lemma toA_ofB (f : B) : toA (ofB f) = φ f := by
  simp [toA, ofB, evalD]

lemma toA_v (i : Fin 3) : toA (v i) = xx i := by
  fin_cases i <;> simp [v, toA, ofB, evalD, φ, F, uv]

lemma back_xx (i : Fin 3) : back (xx i) = v i := by simp [back, xx]

lemma rel : v 0 * v 1 + v 2 ^ 2 = ofB (uv 1) := by
  have h := AdjoinRoot.eval₂_root P
  change (X^2 - C (C (uv 1) - C (uv 0) * X) : Polynomial D).eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_sub, map_mul] at h
  change AdjoinRoot.of P (C (uv 0)) * AdjoinRoot.of P X + AdjoinRoot.root P ^ 2 =
    AdjoinRoot.of P (C (uv 1))
  linear_combination h

lemma back_φ : back.comp φ.toRingHom = ofB := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [φ, back]
  · intro i
    change back (φ (MvPolynomial.X i)) = ofB (uv i)
    simp only [φ, MvPolynomial.aeval_X]
    fin_cases i
    · simp [F, back_xx, v]
    · change back (xx 0 * xx 1 + xx 2 ^ 2) = ofB (uv 1)
      simpa only [map_add, map_mul, map_pow, back_xx] using rel

lemma flat_φ : φ.toRingHom.Flat := by
  have left : back.comp toA = RingHom.id T := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro b
        change back (toA (ofB b)) = ofB b
        rw [toA_ofB]
        exact DFunLike.congr_fun back_φ b
      · change back (toA (AdjoinRoot.of P X)) = AdjoinRoot.of P X
        simp [toA, evalD, back_xx, v]
    · change back (toA (AdjoinRoot.root P)) = AdjoinRoot.root P
      simp [toA, back_xx, v]
  have right : toA.comp back = RingHom.id A := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change toA (back (MvPolynomial.C c)) = MvPolynomial.C c
      simp [back, toA_ofB, φ]
    · intro i
      change toA (back (xx i)) = xx i
      rw [back_xx, toA_v]
  have bij : Function.Bijective toA := ⟨(show Function.LeftInverse back toA from
    DFunLike.congr_fun left).injective, (show Function.RightInverse back toA from
    DFunLike.congr_fun right).surjective⟩
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have : Module.Free D T := hP.free_adjoinRoot
  have h1 : (Polynomial.C : B →+* D).Flat :=
    (RingHom.flat_algebraMap_iff (R := B) (S := D)).mpr inferInstance
  have h2 : (AdjoinRoot.of P).Flat :=
    (RingHom.flat_algebraMap_iff (R := D) (S := T)).mpr inferInstance
  have h3 : ofB.Flat := h1.comp h2
  have fact : toA.comp ofB = φ.toRingHom := RingHom.ext toA_ofB
  exact fact ▸ h3.comp (.of_bijective bij)
end RankDrop
open OMA.S_mo_368831
namespace RankDrop

abbrev Pt := Fin 3 → ℂ
noncomputable def e : Pt := ![1,0,0]
noncomputable def row (p : Pt) : Pt := ![p 1, p 0, 2 * p 2]
noncomputable def W (p : Pt) := Submodule.span ℂ (Set.range (fun j => gradientAt p (F j)))

lemma grad_zero (p : Pt) : gradientAt p (F 0) = e := by
  funext i
  fin_cases i <;> simp [gradientAt, F, xx, e, MvPolynomial.pderiv_X]

lemma grad_one (p : Pt) : gradientAt p (F 1) = row p := by
  funext i
  fin_cases i <;> norm_num [gradientAt, F, xx, row, MvPolynomial.pderiv_X,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, Pi.single_apply]
  all_goals split_ifs with h <;> first | (exfalso; exact h rfl) | (exfalso; revert h; decide) | simp

lemma rank_eq (p : Pt) : tangentRank ⊥ F p = Module.finrank ℂ (W p) := by
  have hz : gradientAt p (0 : A) = 0 := by ext; simp [gradientAt]
  have im : gradientAt p '' ((⊥ : Ideal A) : Set A) = ({0} : Set Pt) := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Ideal.mem_bot.mp ha,hz]
      exact Set.mem_singleton _
    · intro hw
      exact ⟨0, Ideal.zero_mem _, hz.trans (Set.mem_singleton_iff.mp hw).symm⟩
  unfold tangentRank
  have sp : Submodule.span ℂ ({(0 : Pt)} : Set Pt) = ⊥ := Submodule.span_zero_singleton ℂ
  rw [im, sp]
  change Module.finrank ℂ ↥((⊥ : Submodule ℂ Pt) ⊔ W p) -
    Module.finrank ℂ (⊥ : Submodule ℂ Pt) = Module.finrank ℂ (W p)
  rw [show (⊥ : Submodule ℂ Pt) ⊔ W p = W p from bot_sup_eq _]
  simp

lemma line_le (p : Pt) : ℂ ∙ e ≤ W p := by
  apply Submodule.span_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, ← grad_zero p]
  exact Submodule.subset_span ⟨0, rfl⟩

lemma line_dim : Module.finrank ℂ (ℂ ∙ e) = 1 := by
  apply finrank_span_singleton
  intro h
  have he := congrFun h 0
  norm_num [e] at he

lemma origin_rank : tangentRank ⊥ F 0 = 1 := by
  rw [rank_eq, ← line_dim]
  have heq : W 0 = ℂ ∙ e := by
    apply le_antisymm _ (line_le _)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change gradientAt 0 (F 0) ∈ ℂ ∙ e
      rw [grad_zero]
      exact Submodule.mem_span_singleton_self _
    · change gradientAt 0 (F 1) ∈ ℂ ∙ e
      rw [grad_one]
      have hz : row 0 = 0 := by ext i; fin_cases i <;> simp [row]
      rw [hz]
      exact Submodule.zero_mem _
  rw [heq]

lemma lowest (p : Pt) : tangentRank ⊥ F 0 ≤ tangentRank ⊥ F p := by
  rw [origin_rank, rank_eq, ← line_dim]
  exact Submodule.finrank_mono (line_le p)

lemma img_zero (p : Pt) (h : tangentRank ⊥ F p = tangentRank ⊥ F 0) :
    (fun j => MvPolynomial.eval p (F j)) = (0 : Fin 2 → ℂ) := by
  rw [rank_eq, origin_rank] at h
  have heq : ℂ ∙ e = W p := Submodule.eq_of_le_of_finrank_le (line_le p) (by rw [h,line_dim])
  have hr : row p ∈ ℂ ∙ e := by
    rw [heq, ← grad_one p]
    exact Submodule.subset_span ⟨1,rfl⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hr
  have hx := congrFun hs 1
  have hz := congrFun hs 2
  simp [e,row] at hx hz
  funext j
  fin_cases j <;> simp [F,xx, ← hx, hz]
end RankDrop
open RankDrop

theorem OMA.solution : type_of% @OMA.S_mo_368831.main := by
  classical
  intro hall
  let eA := AlgEquiv.quotientBot ℂ A
  let eB := AlgEquiv.quotientBot ℂ B
  let ψ := eA.symm.toAlgHom.comp (φ.comp eB.toAlgHom)
  have fl : ψ.toRingHom.Flat := (RingHom.Flat.of_bijective eB.bijective).comp flat_φ
    |>.comp (RingHom.Flat.of_bijective eA.symm.bijective)
  have : Algebra.Smooth ℂ A := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth ℂ B := ⟨inferInstance, inferInstance⟩
  have hsA : Algebra.Smooth ℂ (A ⧸ (⊥ : Ideal A)) := Algebra.Smooth.of_equiv eA.symm
  have hsB : Algebra.Smooth ℂ (B ⧸ (⊥ : Ideal B)) := Algebra.Smooth.of_equiv eB.symm
  have zero_mem (p : Pt) (g : A) (hg : g ∈ (⊥ : Ideal A)) : MvPolynomial.eval p g = 0 := by
    rw [Ideal.mem_bot.mp hg, map_zero]
  have H := hall 3 2 ⊥ ⊥ (Ideal.isPrime_bot) (Ideal.isPrime_bot) hsA hsB ψ F
    (by intro j; simp [ψ, eA, eB, φ]) fl 0 (zero_mem 0) (fun q _ => lowest q)
  let Z := {q : Pt | (∀ g ∈ (⊥ : Ideal A), MvPolynomial.eval q g = 0) ∧
    tangentRank ⊥ F q = tangentRank ⊥ F 0}
  let ev : B →+* ℂ := MvPolynomial.eval (0 : Fin 2 → ℂ)
  have hi : (⨅ q : Z, RingHom.ker (MvPolynomial.eval (fun j => MvPolynomial.eval q.val (F j)))) =
      RingHom.ker ev := by
    have : Nonempty Z := ⟨⟨0,zero_mem 0,rfl⟩⟩
    have hz (q : Z) := img_zero q.val q.property.2
    simp only [hz, iInf_const, ev]
  change ringKrullDim (B ⧸ (⨅ q : Z, RingHom.ker (MvPolynomial.eval
    (fun j => MvPolynomial.eval q.val (F j))))) = ↑(tangentRank ⊥ F 0) at H
  have sur : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  rw [hi, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective sur),
    ringKrullDim_eq_zero_of_field, origin_rank] at H
  norm_num at H
