import OMAStatements.S_mo_266982
open Filter Polynomial
namespace PF266

def nullIdeal (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] : Ideal (∀ i, F i) where
  carrier := {a | ∀ᶠ i in u, a i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with i hi hj
    exact add_eq_zero_iff_eq_neg.mpr (by simpa [hi,hj])
  smul_mem' := by
    intro a b hb
    filter_upwards [hb] with i hi
    change a i * b i = 0
    rw [hi,mul_zero]

theorem maxNull (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] :
    (nullIdeal u F).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (show ∀ᶠ i in u, (1:F i) = 0 from h).exists
    exact one_ne_zero hi
  · intro J f hJ hf hmem
    have hne := Ultrafilter.eventually_not.mpr (show ¬∀ᶠ i in u, f i=0 from hf)
    let g : ∀ i, F i := fun i => (f i)⁻¹
    have he : (1-g*f) ∈ nullIdeal u F := by
      filter_upwards [hne] with i hi
      change 1 - (f i)⁻¹ * f i = 0
      simp [hi]
    simpa using J.add_mem (hJ he) (J.mul_mem_left g hmem)

theorem quotient_eq (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] (a b : ∀ i, F i) :
    Ideal.Quotient.mk (nullIdeal u F) a = Ideal.Quotient.mk (nullIdeal u F) b ↔
      ∀ᶠ i in u, a i = b i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in u, a i - b i = 0) ↔ _
  simp only [sub_eq_zero]

theorem pullAll {V : ℕ → Type*} [∀ i, Nonempty (V i)] (u : Ultrafilter ℕ)
    (P : ∀ i, V i → Prop) (h : ∀ v : (∀ i, V i), ∀ᶠ i in u, P i (v i)) :
    ∀ᶠ i in u, ∀ x, P i x := by
  classical
  by_contra hn
  have hn' := Ultrafilter.eventually_not.mpr hn
  let v (i : ℕ) := Classical.epsilon (fun x => ¬ P i x)
  obtain ⟨i, h₁, h₂⟩ := (hn'.and (h v)).exists
  exact Classical.epsilon_spec (not_forall.mp h₁) h₂

def product {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → Fin n → Fin n → R)
    (x y : Fin n → R) (l : Fin n) : R := ∑ j, ∑ k, x j * y k * c j k l

def liftVec (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] {n : ℕ}
    (x : ∀ i, Fin n → F i) (j : Fin n) := Ideal.Quotient.mk (nullIdeal u F) (fun i => x i j)

theorem lift_eq (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] {n : ℕ}
    (x y : ∀ i, Fin n → F i) : liftVec u F x = liftVec u F y ↔ ∀ᶠ i in u, x i = y i := by
  simp only [funext_iff, liftVec, quotient_eq, eventually_all]

theorem lift_prod (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] {n : ℕ}
    (c : ∀ i, Fin n → Fin n → Fin n → F i) (x y : ∀ i, Fin n → F i) :
    liftVec u F (fun i => product (c i) (x i) (y i)) =
    product (fun j k => liftVec u F (fun i => c i j k)) (liftVec u F x) (liftVec u F y) := by
  ext l
  let q := Ideal.Quotient.mk (nullIdeal u F)
  change q (fun i => ∑ j, ∑ k, x i j*y i k*c i j k l) = _
  have he : (fun i => ∑ j, ∑ k, x i j*y i k*c i j k l) =
      ∑ j, ∑ k, (fun i => x i j)*(fun i => y i k)*(fun i => c i j k l) := by
    ext i
    simp [Finset.sum_apply]
  rw [he]
  simp [product,liftVec,q,map_sum,map_mul]

theorem lift_zero (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] (n : ℕ) :
    liftVec u F (fun _ => (0 : Fin n → _)) = 0 := by
  ext j
  exact map_zero (Ideal.Quotient.mk _)

end PF266
namespace PF266
theorem finite_comm {F : Type} [Field F] [Finite F] {n : ℕ}
    (c : Fin n → Fin n → Fin n → F) (e : Fin n → F)
    (ha : ∀ x y z, product c (product c x y) z = product c x (product c y z))
    (hl : ∀ x, product c e x = x) (hr : ∀ x, product c x e = x)
    (hd : ∀ x y, product c x y = 0 → x = 0 ∨ y = 0) :
    ∀ x y, product c x y = product c y x := by
  classical
  by_cases h : Subsingleton (Fin n → F)
  · exact fun _ _ => h.elim _ _
  haveI := not_subsingleton_iff_nontrivial.mp h
  let V := Fin n → F
  have hL (x y z : V) : product c x (y+z) = product c x y + product c x z := by
    ext l
    simp [V, product, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hR (x y z : V) : product c (x+y) z = product c x z + product c y z := by
    ext l
    simp [V, product, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  letI ringV : Ring V := @Ring.ofMinimalAxioms V _ ⟨product c⟩ _ _ ⟨e⟩
    add_assoc zero_add neg_add_cancel ha hl hr hL hR
  have aux (A : Type) [Ring A] [Finite A] [Nontrivial A]
      (hnd : ∀ x y : A, x*y=0 → x=0 ∨ y=0) : ∀ x y : A, x*y=y*x := by
    letI : NoZeroDivisors A := ⟨fun {x y} => hnd x y⟩
    letI : IsDomain A := NoZeroDivisors.to_isDomain A
    exact (Finite.isDomain_to_isField A).mul_comm
  exact @aux V ringV inferInstance inferInstance hd

theorem basis_product {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {n : ℕ}
    (b : Module.Basis (Fin n) K D) (x y : Fin n → K) :
    product (fun j k => b.equivFun (b j*b k)) x y =
      b.equivFun (b.equivFun.symm x * b.equivFun.symm y) := by
  ext l
  simp only [Module.Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, product, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem division_comm (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, Finite (F i)]
    [hmax : (nullIdeal u F).IsMaximal]
    (D : Type) [DivisionRing D] [Algebra ((∀ i, F i) ⧸ nullIdeal u F) D]
    [Module.Finite ((∀ i, F i) ⧸ nullIdeal u F) D] (a b' : D) : a*b'=b'*a := by
  classical
  let K := (∀ i, F i) ⧸ nullIdeal u F
  letI : Field K := Ideal.Quotient.field _
  let n := Module.finrank K D
  let b := Module.finBasis K D
  let q := Ideal.Quotient.mk (nullIdeal u F)
  have surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose rep hrep using surj
  let reps (x : Fin n → K) (i : ℕ) (j : Fin n) := rep (x j) i
  have hrepv (x : Fin n → K) : liftVec u F (reps x) = x := funext fun j => hrep (x j)
  let c (i : ℕ) (j k : Fin n) := reps (b.equivFun (b j*b k)) i
  let e := reps (b.equivFun 1)
  let val (x : ∀ i, Fin n → F i) : D := b.equivFun.symm (liftVec u F x)
  have eqv (x y : ∀ i, Fin n → F i) : val x = val y ↔ ∀ᶠ i in u, x i = y i := by
    rw [← lift_eq]
    exact b.equivFun.symm.injective.eq_iff
  have vmul (x y : ∀ i, Fin n → F i) :
      val (fun i => product (c i) (x i) (y i)) = val x * val y := by
    unfold val
    rw [lift_prod]
    simp only [c,hrepv,basis_product,LinearEquiv.symm_apply_apply]
  have vone : val e = 1 := by simp [val,e,hrepv]
  have vzero : val (fun i => 0) = 0 := by simp [val,lift_zero]
  have assocL : ∀ᶠ i in u, ∀ x y z,
      product (c i) (product (c i) x y) z = product (c i) x (product (c i) y z) := by
    apply pullAll u; intro x; apply pullAll u; intro y; apply pullAll u; intro z
    apply (eqv _ _).mp
    simp only [vmul,mul_assoc]
  have leftL : ∀ᶠ i in u, ∀ x, product (c i) (e i) x = x := by
    apply pullAll u; intro x
    apply (eqv _ _).mp
    rw [vmul,vone,one_mul]
  have rightL : ∀ᶠ i in u, ∀ x, product (c i) x (e i) = x := by
    apply pullAll u; intro x
    apply (eqv _ _).mp
    rw [vmul,vone,mul_one]
  have domainL : ∀ᶠ i in u, ∀ x y, product (c i) x y = 0 → x = 0 ∨ y = 0 := by
    apply pullAll u; intro x; apply pullAll u; intro y
    rw [Ultrafilter.eventually_imp, Ultrafilter.eventually_or]
    intro hz
    have hz' := (eqv _ _).mpr hz
    rw [vmul,vzero] at hz'
    rcases mul_eq_zero.mp hz' with hx|hy
    · left; exact (eqv x (fun _ => 0)).mp (hx.trans vzero.symm)
    · right; exact (eqv y (fun _ => 0)).mp (hy.trans vzero.symm)
  let x := reps (b.equivFun a)
  let y := reps (b.equivFun b')
  have hc : ∀ᶠ i in u, product (c i) (x i) (y i) = product (c i) (y i) (x i) := by
    filter_upwards [assocL,leftL,rightL,domainL] with i ha hl hr hd
    exact finite_comm _ _ ha hl hr hd _ _
  have hh := (eqv _ _).mpr hc
  rw [vmul,vmul] at hh
  simpa [val,x,y,hrepv] using hh
end PF266
namespace PF266

theorem brauer_small (K : Type) [Field K]
    (hc : ∀ (D : Type) [DivisionRing D] [Algebra K D] [Module.Finite K D], ∀ x y : D, x*y=y*x) :
    Subsingleton (BrauerGroup.{0,0} K) := by
  classical
  let base : CSA.{0,0} K := { toAlgCat := AlgCat.of K K }
  have trivial (A : CSA.{0,0} K) : IsBrauerEquivalent A base := by
    letI := IsArtinianRing.of_finite K A
    obtain ⟨n, hn, D, dD, aD, fD, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
    letI := hn
    letI := Algebra.IsCentral.of_algEquiv K A _ e
    have hs : Function.Surjective (algebraMap K D) := by
      intro v
      have hd : v ∈ Subalgebra.center K D := Subalgebra.mem_center_iff.mpr fun b => hc D b v
      have hz : Matrix.scalar (Fin n) v ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
        rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
        exact ⟨v,hd,rfl⟩
      obtain ⟨r,hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hz)
      refine ⟨r, ?_⟩
      simpa [Matrix.algebraMap_matrix_apply,Matrix.scalar_apply] using
        congrArg (fun m : Matrix (Fin n) (Fin n) D => m 0 0) hr
    let d := AlgEquiv.ofBijective (Algebra.ofId K D) ⟨(algebraMap K D).injective,hs⟩
    refine ⟨1,n,one_ne_zero,NeZero.ne n,?_⟩
    let oneMat := Matrix.scalarAlgHom (Fin 1) K (α:=A)
    have hOne : Function.Bijective oneMat := by
      constructor
      · intro x y h
        simpa [oneMat,Matrix.scalar_apply] using congrArg (fun M : Matrix (Fin 1) (Fin 1) A => M 0 0) h
      · intro M
        refine ⟨M 0 0, ?_⟩
        ext i j
        fin_cases i; fin_cases j
        simp [oneMat,Matrix.scalar_apply]
    exact ⟨(AlgEquiv.ofBijective oneMat hOne).symm.trans (e.trans d.symm.mapMatrix)⟩
  constructor
  intro x y
  induction x using Quotient.inductionOn with | _ A =>
    induction y using Quotient.inductionOn with | _ B =>
      exact Quotient.sound ((trivial A).trans (trivial B).symm)

theorem quadratic_witness (K : Type) [Field K] [CharZero K] (d : K) (hd : ¬IsSquare d) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsGalois K L),
      (¬Function.Surjective (algebraMap K L)) ∧
      ∀ σ τ : L ≃ₐ[K] L, σ.trans τ = τ.trans σ := by
  classical
  let f : K[X] := X^2-C d
  have hi : Irreducible f := X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun a ha =>
    hd ⟨a,by rw [← ha,pow_two]⟩)
  letI : Fact (Irreducible f) := ⟨hi⟩
  let L := AdjoinRoot f
  have hdim : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  letI : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · intro h
    have ho := Module.finrank_of_bijective_algebraMap ⟨(algebraMap K L).injective,h⟩
    omega
  · intro σ τ
    exact IsMulCommutative.is_comm.comm τ σ

end PF266

open Filter PF266 in
theorem OMA.disproof : ¬(type_of% @OMA.S_mo_266982.main) := by
  classical
  choose p hp hprime using fun i : ℕ => Nat.exists_infinite_primes (i+3)
  let F (i : ℕ) := ZMod (p i)
  letI (i : ℕ) : Fact (p i).Prime := ⟨hprime i⟩
  let u := hyperfilter ℕ
  let J := nullIdeal u F
  letI : J.IsMaximal := maxNull u F
  let K := (∀ i, F i) ⧸ J
  letI : Field K := Ideal.Quotient.field J
  let q := Ideal.Quotient.mk J
  letI : CharZero K := by
    constructor
    intro a b he
    have he' : q (a:∀ i, F i) = q (b:∀ i, F i) := by rw [map_natCast,map_natCast]; exact he
    have hev := (quotient_eq u F _ _).mp he'
    have hlarge : ∀ᶠ i in u, max a b ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
    obtain ⟨i, heq, hlarge'⟩ := (hev.and hlarge).exists
    have ha : a < p i := by have := hp i; omega
    have hb : b < p i := by have := hp i; omega
    change (a:ZMod (p i)) = b at heq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg ZMod.val heq
  have nonsq (i : ℕ) : ∃ v : F i, ¬IsSquare v := by
    apply FiniteField.exists_nonsquare
    rw [show ringChar (F i) = p i from ringChar.eq (F i) (p i)]
    have := hp i
    omega
  choose v hv using nonsq
  have hd : ¬ IsSquare (q v) := by
    rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul] at hw
    obtain ⟨i,hi⟩ := ((quotient_eq u F _ _).mp hw).exists
    exact hv i ⟨w i,hi⟩
  obtain ⟨L,fL,aL,gL,hs,hg⟩ := quadratic_witness K (q v) hd
  intro claim
  have hn := claim K L hs hg
  haveI := brauer_small K (division_comm u F)
  exact not_nontrivial _ hn
