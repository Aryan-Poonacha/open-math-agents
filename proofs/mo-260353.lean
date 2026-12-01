import OMAStatements.S_mo_260353

namespace OMA.CleanSocle

open Function LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma finite_piece {d : R} (hd : d ∈ sSup {I : Ideal R | IsAtom I}) :
    ∃ I : Ideal R, d ∈ I ∧ IsArtinian R I ∧ IsNoetherian R I := by
  classical
  rw [sSup_eq_iSup'] at hd
  refine Submodule.iSup_induction (fun I : {I : Ideal R // IsAtom I} => I.1)
    (motive := fun x => ∃ I : Ideal R, x ∈ I ∧ IsArtinian R I ∧ IsNoetherian R I)
    hd ?_ ?_ ?_
  · intro I x hx
    have : IsSimpleModule R I.1 := isSimpleModule_iff_isAtom.mpr I.2
    exact ⟨I.1, hx, inferInstance, inferInstance⟩
  · exact ⟨⊥, (⊥ : Ideal R).zero_mem, inferInstance, inferInstance⟩
  · rintro x y ⟨I, hx, hI, nI⟩ ⟨J, hy, hJ, nJ⟩
    exact ⟨I ⊔ J, Submodule.add_mem_sup hx hy, inferInstance, inferInstance⟩

private lemma commute_apply (f : Module.End R M) (n : ℕ) (x : M) :
    (f^n) (f x) = f ((f^n) x) :=
  DFunLike.congr_fun (pow_mul_comm' f n) x

private lemma powrange_mem (f : Module.End R M) (n : ℕ) :
    ∀ x ∈ LinearMap.range (f^n), f x ∈ LinearMap.range (f^n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, commute_apply f n x⟩

private lemma restrict_pow_val (f : Module.End R M) {J : Submodule R M}
    (h : ∀ x ∈ J, f x ∈ J) (n : ℕ) (x : J) :
    (((f.restrict h ^ n) x : J) : M) = (f^n) x := by
  rw [Module.End.pow_restrict]
  rfl

private lemma finite_stable (f : Module.End R M) [IsArtinian R M] [IsNoetherian R M] :
    ∃ n : ℕ, Bijective (f.restrict (powrange_mem f n)) := by
  obtain ⟨n, hn : ∀ m, n ≤ m → LinearMap.range (f ^ n) = LinearMap.range (f ^ m)⟩ :=
    IsArtinian.monotone_stabilizes f.iterateRange
  refine ⟨n, IsNoetherian.bijective_of_surjective_endomorphism _ ?_⟩
  rintro ⟨z, hz⟩
  rw [hn (n+1) (Nat.le_succ n)] at hz
  obtain ⟨x, hx⟩ := hz
  exact ⟨⟨(f^n) x, ⟨x, rfl⟩⟩, Subtype.ext (by simpa [pow_succ', Module.End.mul_apply] using hx)⟩

-- In the finite-length defect submodule the powers of f have stable image W.
-- On the larger image P, every p differs from f(p) by an element of W.
private lemma extend_stable (f : Module.End R M) (J : Submodule R M)
    [IsArtinian R J] [IsNoetherian R J] (hj : ∀ x ∈ J, f x ∈ J)
    (defect : ∀ x, f (f x) - f x ∈ J) :
    ∃ n : ℕ, Bijective (f.restrict (powrange_mem f n)) := by
  let A : Module.End R J := f.restrict hj
  obtain ⟨m, hA⟩ := finite_stable A
  let W := LinearMap.range (A^m)
  let B : Module.End R W := A.restrict (powrange_mem A m)
  let P := LinearMap.range (f^(m+1))
  let F : Module.End R P := f.restrict (powrange_mem f (m+1))
  let incl : W →ₗ[R] M := J.subtype.comp W.subtype
  have hi : Injective incl := J.injective_subtype.comp W.injective_subtype
  have commute (w : W) : incl (B w) = f (incl w) := rfl
  have embed (w : W) : incl w ∈ P := by
    obtain ⟨v, hv : B v = w⟩ := hA.surjective w
    obtain ⟨y, hy⟩ := v.2
    refine ⟨(y : M), ?_⟩
    rw [← hv, commute, pow_succ', Module.End.mul_apply]
    congr 1
    exact (restrict_pow_val f hj m y).symm.trans (congrArg Subtype.val hy)
  have difference (p : P) : ∃ w : W, incl w = f p - p := by
    obtain ⟨y, hy⟩ := p.2
    let j : J := ⟨f (f y) - f y, defect y⟩
    refine ⟨⟨(A^m) j, ⟨j, rfl⟩⟩, ?_⟩
    change ((A^m) j : M) = f p - p
    rw [restrict_pow_val f hj, ← hy]
    change (f^m) (f (f y) - f y) = _
    rw [map_sub, pow_succ, Module.End.mul_apply, commute_apply f m (f y)]
  refine ⟨m+1, ?_⟩
  change Bijective F
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hp' : f p = 0 := congrArg Subtype.val hp
    obtain ⟨w, hw⟩ := difference p
    have he : B w = 0 := hi (by rw [commute, hw, hp', zero_sub, map_neg, hp', map_zero, neg_zero])
    have hw0 : w = 0 := hA.injective (he.trans (map_zero B).symm)
    rw [hw0, map_zero, hp', zero_sub] at hw
    exact Subtype.ext (by simpa using (congrArg Neg.neg hw).symm)
  · intro p
    obtain ⟨w, hw⟩ := difference p
    obtain ⟨v, hv : B v = w⟩ := hA.surjective w
    refine ⟨⟨(p : M) - incl v, P.sub_mem p.2 (embed v)⟩, Subtype.ext ?_⟩
    change f ((p : M) - incl v) = p
    rw [map_sub, ← commute, hv, hw]
    abel

-- Once f is invertible on the image of a power, the complementary
-- kernel is nilpotent. Subtract the projection onto this kernel.
private lemma clean_end (f : Module.End R M) (n : ℕ)
    (hb : Bijective (f.restrict (powrange_mem f n))) :
    ∃ e : Module.End R M, IsIdempotentElem e ∧ IsUnit (f - e) := by
  let K := LinearMap.ker (f^n)
  let P := LinearMap.range (f^n)
  let F : Module.End R P := f.restrict (powrange_mem f n)
  have hpow : Bijective ⇑(F^n) :=
    (Module.End.isUnit_iff _).mp (((Module.End.isUnit_iff _).mpr hb).pow n)
  have valF (p : P) : (((F^n) p : P) : M) = (f^n) p :=
    restrict_pow_val f (powrange_mem f n) n p
  have hc : IsCompl K P := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      have h : (F^n) ⟨x,hy⟩ = 0 := Subtype.ext ((valF _).trans hx)
      exact congrArg Subtype.val (hpow.injective (h.trans (map_zero _).symm))
    · apply codisjoint_iff.mpr
      apply Submodule.eq_top_iff'.mpr
      intro x
      obtain ⟨p, he⟩ := hpow.surjective ⟨(f^n) x, ⟨x, rfl⟩⟩
      have hp : (f^n) p = (f^n) x := (valF p).symm.trans (congrArg Subtype.val he)
      apply Submodule.mem_sup.mpr
      exact ⟨x-p, by change (f^n) (x-p) = 0; rw [map_sub, hp, sub_self],
        p, p.2, sub_add_cancel ..⟩
  have hk (x : M) (hx : x ∈ K) : f x ∈ K := by
    change (f^n) (f x) = 0
    rw [commute_apply, show (f^n) x = 0 from hx, map_zero]
  let N : Module.End R K := f.restrict hk
  have hn : IsNilpotent N := by
    refine ⟨n, LinearMap.ext fun k => Subtype.ext ?_⟩
    exact (restrict_pow_val f hk n k).trans k.2
  have nb : Bijective ⇑(N - 1) := by
    apply (Module.End.isUnit_iff _).mp
    simpa using hn.isUnit_one_sub.neg
  let e := K.projection P hc
  let S := K.prodEquivOfIsCompl P hc
  refine ⟨e, Submodule.isIdempotentElem_projection hc, (Module.End.isUnit_iff _).mpr ?_⟩
  have eq : ⇑(f-e) = S ∘ Prod.map (⇑(N-1)) (⇑F) ∘ S.symm := by
    funext x
    obtain ⟨⟨k,p⟩, rfl⟩ := S.surjective x
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, Prod.map_apply]
    change f ((k : M) + p) - e ((k : M) + p) = ((f k - k) + f p)
    rw [map_add, map_add, show e k = k from Submodule.projection_apply_of_mem_left hc k.2,
      show e p = 0 from Submodule.projection_apply_of_mem_right hc p.2]
    abel
  rw [eq]
  exact S.bijective.comp ((nb.prodMap hb).comp S.symm.bijective)

private lemma clean_elem (a : R) (ha : a*a-a ∈ sSup {I : Ideal R | IsAtom I}) :
    ∃ u e : R, IsUnit u ∧ e*e = e ∧ a = u+e := by
  obtain ⟨I, hd, hAI, hNI⟩ := finite_piece ha
  let d := a*a-a
  let J : Submodule R R := Submodule.span R {d}
  have hJI : J ≤ I := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  let _ : IsArtinian R J := isArtinian_of_le hJI
  let _ : IsNoetherian R J := isNoetherian_of_le hJI
  let f : Module.End R R := LinearMap.mulRight R a
  have dc : d*a = a*d := by dsimp [d]; noncomm_ring
  have hj (x : R) (hx : x ∈ J) : f x ∈ J := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c*a, ?_⟩
    change (c*a)*d = (c*d)*a
    rw [mul_assoc, mul_assoc, dc]
  have defect (x : R) : f (f x) - f x ∈ J := by
    apply Submodule.mem_span_singleton.mpr
    exact ⟨x, by change x*(a*a-a) = (x*a)*a-x*a; noncomm_ring⟩
  obtain ⟨n, hb⟩ := extend_stable f J hj defect
  obtain ⟨q, he, hu⟩ := clean_end f n hb
  have qval (r : R) : q r = r * q 1 := by
    simpa only [smul_eq_mul, mul_one] using q.map_smul r (1 : R)
  refine ⟨a - q 1, q 1, ?_, ?_, (sub_add_cancel ..).symm⟩
  · apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    have eq : (fun x : R => x * (a-q 1)) = (f-q) := by
      funext x
      change x*(a-q 1) = x*a-q x
      rw [mul_sub, qval x]
    rw [eq]
    exact (Module.End.isUnit_iff _).mp hu
  · exact (qval (q 1)).symm.trans (DFunLike.congr_fun (show q*q = q from he) 1)

end OMA.CleanSocle

open OMA.CleanSocle MulOpposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260353.main) := by
  rintro ⟨R, s, _, notClean, hSoc⟩
  apply notClean
  intro x
  have hd : op x * op x - op x ∈ sSup {I : Ideal Rᵐᵒᵖ | IsAtom I} := by
    simpa using hSoc x
  obtain ⟨u,e,hu,he,hx⟩ := clean_elem (op x) hd
  refine ⟨unop u, unop e, isUnit_unop.mpr hu, ?_, ?_⟩
  · simpa using congrArg unop he
  · simpa using congrArg unop hx
