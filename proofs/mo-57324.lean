import OMAStatements.S_mo_57324

open OMA.S_mo_57324 MvPolynomial

private theorem fractionValue_unique {F : Type*} [Field F] {n d : VarPoly F}
    (hd : d ≠ 0) {x : I → AlgebraicClosure F} {u v : AlgebraicClosure F}
    (hu : hasValue n d x u) (hv : hasValue n d x v) : u = v := by
  let ev := eval₂Hom (algebraMap F (AlgebraicClosure F)) x
  rcases hu with ⟨p, q, h₁, hq, hp⟩
  rcases hv with ⟨p', q', h₂, hq', hp'⟩
  have cross : p * q' = p' * q := by
    apply mul_right_cancel₀ hd
    linear_combination q * h₂ - q' * h₁
  have h := congrArg ev cross
  change ev (p * q') = ev (p' * q) at h
  change ev p = u * ev q at hp
  change ev p' = v * ev q' at hp'
  rw [map_mul, map_mul, hp, hp'] at h
  apply mul_right_cancel₀ (mul_ne_zero hq hq')
  calc
    u * (ev q * ev q') = u * ev q * ev q' := (mul_assoc _ _ _).symm
    _ = v * ev q' * ev q := h
    _ = v * (ev q * ev q') := by ring

private theorem fractionValue_rename {F : Type*} [Field F] {n d : VarPoly F}
    (hd : d ≠ 0) (g : G) (hg : fixesFraction n d g)
    {x : I → AlgebraicClosure F} {v : AlgebraicClosure F}
    (h : hasValue n d (x ∘ g) v) : hasValue n d x v := by
  rcases h with ⟨p, q, heq, hn, hv⟩
  let R := rename (R := F) (fun j => g j)
  have hi : Function.Injective R := rename_injective _ g.injective
  have hRd : R d ≠ 0 := by
    intro hz
    exact hd (hi (hz.trans (map_zero R).symm))
  have hr : R n * R q = R p * R d := by simpa only [map_mul] using congrArg R heq
  change R n * d = n * R d at hg
  refine ⟨R p, R q, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hRd
    linear_combination d * hr - R q * hg
  · simpa only [R, eval₂Hom_rename] using hn
  · simpa only [R, eval₂Hom_rename] using hv

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  classical
  rintro ⟨F, inst, n, d, H, r, T, hd, hH, _, htrans, _, _, hT⟩
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  let P : Polynomial F := (Polynomial.X - Polynomial.C 1) * Polynomial.X ^ 5
  let a : I → K := fun i => if i = 0 then 1 else 0
  have hmon : P.Monic := (monic_X_sub_C (1 : F)).mul (monic_X.pow 5)
  have hdeg : P.natDegree = 6 := by
    dsimp [P]
    rw [Monic.natDegree_mul (monic_X_sub_C _) (monic_X.pow _)]
    rw [natDegree_X_sub_C, natDegree_X_pow]
  have ha : P.map ι = rootPoly (ι P.leadingCoeff) a := by
    rw [hmon.leadingCoeff, map_one]
    simp [P, a, rootPoly, Fin.prod_univ_succ]
    <;> ring
  obtain ⟨hdeg', hinv, ht⟩ := hT P hdeg
  obtain ⟨b, hb, hbpoly⟩ := ht a ha
  have hconst (i : I) : b i = b 0 := by
    obtain ⟨h, hh⟩ := htrans ((r i).symm 0) ((r 0).symm 0)
    have he (j : I) : a ((r 0) ((h : G) j)) = a ((r i) j) := by
      have key : (r 0) ((h : G) j) = 0 ↔ (r i) j = 0 := by
        rw [← (r 0).eq_symm_apply, ← (r i).eq_symm_apply, ← hh, (h : G).injective.eq_iff]
      simp only [a, key]
    have hv : hasValue n d ((fun j => a ((r 0) j)) ∘ (h : G)) (b i) := by
      simpa only [Function.comp_def, he] using hb i
    exact fractionValue_unique hd (fractionValue_rename hd _ ((hH _).mp h.property) hv) (hb 0)
  have hbfun : b = fun _ => b 0 := funext hconst
  obtain ⟨c, hc, hcpoly⟩ := (hT (T P) hdeg').2.2 b hbpoly
  have hcconst (i : I) : c i = c 0 := by
    rw [hbfun] at hc
    exact fractionValue_unique hd (hc i) (hc 0)
  have hcfun : c = fun _ => c 0 := funext hcconst
  rw [hinv, hcfun, hmon.leadingCoeff] at hcpoly
  have heval (t : K) :
      (t - 1) * t ^ 5 = (t - c 0) ^ 6 := by
    simpa [P, rootPoly] using congrArg (Polynomial.eval t) hcpoly
  have hc0 : c 0 = 0 := by simpa using (heval 0).symm
  have h1 := heval 1
  simp [hc0] at h1
