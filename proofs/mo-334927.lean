import OMAStatements.S_mo_334927

open Set MvPolynomial
open scoped BigOperators Cardinal

namespace OMA.Mo334927

variable {n : ℕ}

theorem some_coord {V : Set (Fin n → ℂ)} (hV : V.Infinite) :
    ∃ i, ((fun x : Fin n → ℂ => x i) '' V).Infinite := by
  by_contra! h
  let S (i : Fin n) := (fun x : Fin n → ℂ => x i) '' V
  haveI (i : Fin n) : Finite (S i) := h i
  let f (x : V) (i : Fin n) : S i := ⟨x.val i,⟨x,x.property,rfl⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun he i)))
  exact hV (Finite.of_injective f inj)

theorem representative (p : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (a : ℂ)
    (ha : ∀ x, (∀ j, eval x (p j) = 0) → x i ≠ a) :
    ∃ r : MvPolynomial (Fin n) ℂ, ∀ x, (∀ j, eval x (p j) = 0) →
      (x i - a) * eval x r = 1 := by
  let J := Ideal.span (range p)
  let g : MvPolynomial (Fin n) ℂ := X i - C a
  let K := Ideal.span {g}
  have full : J ⊔ K = ⊤ := by
    by_contra hh
    obtain ⟨M,hM,hinc⟩ := Ideal.exists_le_maximal _ hh
    obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    have holds (q) (hq : q ∈ J ⊔ K) : eval x q = 0 :=
      (mem_vanishingIdeal_singleton_iff x q).mp (hx ▸ hinc hq)
    have hsys (j : Fin n) : eval x (p j) = 0 :=
      holds _ ((le_sup_left : J ≤ J ⊔ K) (Ideal.subset_span (mem_range_self j)))
    have hg := holds g ((le_sup_right : K ≤ J ⊔ K) (Ideal.subset_span (mem_singleton g)))
    exact ha x hsys (sub_eq_zero.mp (by simpa [g] using hg))
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ J ⊔ K := full ▸ Submodule.mem_top
  obtain ⟨q,hq,b,hb,eq⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨r,fun x hx => ?_⟩
  have hker : J ≤ RingHom.ker (eval x) := Ideal.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact hx j)
  have hq0 : eval x q = 0 := hker hq
  have he := congrArg (eval x) eq
  simpa [hr,g,hq0] using he

theorem independent (p : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (a : ℝ → ℂ)
    (r : ℝ → MvPolynomial (Fin n) ℂ) (inj : Function.Injective a)
    (hr : ∀ t x, (∀ j, eval x (p j) = 0) → (x i-a t)*eval x (r t)=1)
    (hi : ((fun x : Fin n → ℂ => x i) '' {x | ∀ j, eval x (p j) = 0}).Infinite) :
    LinearIndependent ℂ r := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c he t ht
  let H : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (c k) *
    ∏ j ∈ s.erase k, (Polynomial.X - Polynomial.C (a j))
  have ev (z : ℂ) : H.eval z = ∑ k ∈ s, c k * ∏ j ∈ s.erase k, (z-a j) := by
    simp [H,Polynomial.eval_finsetSum,Polynomial.eval_prod]
  have zero : H = 0 := by
    apply H.eq_zero_of_infinite_isRoot
    apply hi.mono
    rintro z ⟨x,hx,rfl⟩
    change H.eval (x i) = 0
    have eq := congrArg (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) he
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at eq
    change ∑ k ∈ s, c k * eval x (r k) = 0 at eq
    rw [ev]
    calc
      _ = ∑ k ∈ s, (c k * eval x (r k)) * ∏ j ∈ s, (x i - a j) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← s.prod_erase_mul (fun j => x i-a j) hk]
        linear_combination -(c k*(∏ j ∈ s.erase k, (x i - a j)))*(hr k x hx)
      _ = 0 := by rw [← Finset.sum_mul,eq,zero_mul]
  have hz : H.eval (a t) = 0 := by rw [zero]; simp
  rw [ev,Finset.sum_eq_single t] at hz
  · exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr (fun j hj =>
      sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (inj h).symm)))
  · intro k hk hkt
    have hmem := Finset.mem_erase.mpr ⟨hkt.symm,ht⟩
    rw [Finset.prod_eq_zero hmem (sub_self (a t)),mul_zero]
  · exact fun h => (h ht).elim

end OMA.Mo334927

open OMA.Mo334927

theorem OMA.solution : type_of% @OMA.S_mo_334927.main := by
  intro n p
  dsimp only
  intro _ hinf hb
  obtain ⟨i,hi⟩ := some_coord hinf
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let a (t : ℝ) : ℂ := ⟨M+1,t⟩
  have inj : Function.Injective a := fun t u he => congrArg Complex.im he
  have ha (t : ℝ) (x : Fin n → ℂ) (hx : ∀ j, eval x (p j) = 0) : x i ≠ a t := by
    intro eq
    have le := (Complex.re_le_norm (x i)).trans ((norm_le_pi_norm x i).trans (hM x hx))
    rw [eq] at le
    change M+1 ≤ M at le
    linarith
  choose r hr using fun t => representative p i (a t) (ha t)
  have hdim := (independent p i a r inj hr hi).cardinal_le_rank
  rw [MvPolynomial.rank_eq_lift,Cardinal.lift_id,Cardinal.mk_real] at hdim
  exact Cardinal.aleph0_lt_continuum.not_ge (hdim.trans Cardinal.mk_le_aleph0)
