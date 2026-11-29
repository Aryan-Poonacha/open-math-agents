import OMAStatements.S_mo_434760

open MvPolynomial Matrix
namespace AffineInv

variable {k G : Type*} [Field k] (A : Subalgebra k (G → k))

private def Sep (F : G → G → k) : Prop :=
  ∃ (t : Type) (_ : Fintype t) (a b : t → A), ∀ x y, F x y = ∑ i, (a i).val x * (b i).val y

private lemma simple (a b : A) : Sep A (fun x y => a.val x*b.val y) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b,fun _ _ => by simp⟩

private lemma addSep {F H : G → G → k} (hf : Sep A F) (hh : Sep A H) :
    Sep A (fun x y => F x y + H x y) := by
  obtain ⟨t,ht,a,b,ha⟩ := hf
  obtain ⟨s,hs,c,d,hc⟩ := hh
  exact ⟨t ⊕ s,inferInstance,Sum.elim a c,Sum.elim b d,fun x y => by
    simp [Fintype.sum_sum_type,ha,hc]⟩

private lemma mulSep {F H : G → G → k} (hf : Sep A F) (hh : Sep A H) :
    Sep A (fun x y => F x y * H x y) := by
  obtain ⟨t,ht,a,b,ha⟩ := hf
  obtain ⟨s,hs,c,d,hc⟩ := hh
  refine ⟨t × s,inferInstance,fun ij => a ij.1*c ij.2,fun ij => b ij.1*d ij.2,?_⟩
  intro x y
  simp [Fintype.sum_prod_type,ha,hc,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma evalSep {σ : Type*} (c : σ → G → G → k) (hc : ∀ i, Sep A (c i))
    (p : MvPolynomial σ k) : Sep A (fun x y => eval (fun i => c i x y) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa using simple A (algebraMap k A r) 1
  | add p q hp hq =>
    simpa only [map_add] using addSep A hp hq
  | mul_X p i hp =>
    simpa only [map_mul,eval_X] using mulSep A hp (hc i)

private lemma col (F : G → G → k) (hF : Sep A F) (g : G) : (fun x => F x g) ∈ A := by
  obtain ⟨t,_,a,b,h⟩ := hF
  have he : (fun x => F x g) = ∑ i, (b i).val g • (a i).val := by
    funext x
    simp [h,Finset.sum_apply,mul_comm]
  rw [he]
  exact A.sum_mem fun i _ => A.smul_mem (a i).property _

private lemma coefficient (F : G → G → k) (hF : Sep A F) (L : (G → k) →ₗ[k] k) :
    (fun g => L (fun x => F x g)) ∈ A := by
  obtain ⟨t,_,a,b,h⟩ := hF
  have he (g : G) : (fun x => F x g) = ∑ i, (b i).val g • (a i).val := by
    funext x
    simp [h,Finset.sum_apply,mul_comm]
  have hfun : (fun g => L (fun x => F x g)) = ∑ i, L (a i).val • (b i).val := by
    funext g
    simp [he,Finset.sum_apply,mul_comm]
  rw [hfun]
  exact A.sum_mem fun i _ => A.smul_mem (b i).property _

private lemma finiteCols (F : G → G → k) (hF : Sep A F) :
    FiniteDimensional k (Submodule.span k (Set.range fun g x => F x g)) := by
  obtain ⟨t,_,a,b,h⟩ := hF
  let S := Submodule.span k (Set.range fun i => (a i).val)
  letI : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have he : (fun x => F x g) = ∑ i, (b i).val g • (a i).val := by
    funext x
    simp [h,Finset.sum_apply,mul_comm]
  change (fun x => F x g) ∈ S
  rw [he]
  exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

private abbrev Points {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) :=
  {x : Fin n → k // ∀ p ∈ I, eval x p = 0}

private noncomputable def ev {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) :
    MvPolynomial (Fin n) k →ₐ[k] (Points I → k) := Pi.algHom k _ fun x => aeval x.val

private lemma evAt {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)) (p) (x : Points I) :
    ev I p x = eval x.val p := by change aeval x.val p = _; rw [aeval_eq_eval]

private lemma regularUnit [IsAlgClosed k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (a : (ev I).range) (ha : ∀ x : Points I, a.val x ≠ 0) : IsUnit a := by
  classical
  obtain ⟨p,hp⟩ := a.property
  change ev I p = a.val at hp
  let J := I ⊔ Ideal.span {p}
  have hZ : zeroLocus k J = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hi : ∀ f ∈ I, eval x f = 0 := fun f hf => by
      simpa only [aeval_eq_eval] using hx f ((show I ≤ J from le_sup_left) hf)
    let x' : Points I := ⟨x,hi⟩
    apply ha x'
    rw [← hp,evAt]
    exact hx p ((show Ideal.span {p} ≤ J from le_sup_right) (Ideal.subset_span (by simp)))
  have ht : J = ⊤ := Ideal.radical_eq_top.mp (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k),hZ,vanishingIdeal_empty])
  have h1 : (1 : MvPolynomial (Fin n) k) ∈ J := ht ▸ Submodule.mem_top
  obtain ⟨f,hf,g,hg,hfg⟩ := Submodule.mem_sup.mp h1
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hg
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨ev I q,⟨q,rfl⟩⟩,?_⟩
  apply Subtype.ext
  funext x
  change a.val x * ev I q x = 1
  rw [← hp,evAt,evAt]
  have h := congrArg (eval x.val) hfg
  simpa [x.property f hf] using h


private def rightShift [Group G] (g : G) : (G → k) →ₗ[k] (G → k) where
  toFun w x := w (x*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma invertRegular [Group G]
    (multi : ∀ f ∈ A, Sep A (fun x y => f (x*y)))
    (units : ∀ d : A, (∀ g : G, d.val g ≠ 0) → IsUnit d)
    (f : G → k) (hf : f ∈ A) : (fun g => f g⁻¹) ∈ A := by
  classical
  let tr := fun g : G => rightShift (k := k) g
  let W := Submodule.span k (Set.range fun g => tr g f)
  letI : FiniteDimensional k W := finiteCols A _ (multi f hf)
  have hreg : W ≤ A.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact col A _ (multi f hf) g
  have stable (g : G) : W ≤ W.comap (tr g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    apply Submodule.subset_span
    refine ⟨g*y,?_⟩
    funext x
    change f (x*(g*y)) = f ((x*g)*y)
    rw [mul_assoc]
  let ρ : G →* Module.End k W := {
    toFun := fun g => (tr g).restrict (stable g)
    map_one' := by ext w x; change w.val (x*1) = w.val x; simp
    map_mul' := by intro g h; ext w x; change w.val (x*(g*h)) = w.val ((x*g)*h); rw [mul_assoc] }
  let β := Module.finBasis k W
  let ι := Fin (Module.finrank k W)
  let M : G →* Matrix ι ι k := (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp ρ
  have regM (i j : ι) : (fun g => M g i j) ∈ A := by
    obtain ⟨L,hL⟩ := (β.coord i).exists_extend
    have he (g : G) : M g i j = L (fun x => (β j).val (x*g)) := by
      change LinearMap.toMatrixAlgEquiv β (ρ g) i j = _
      rw [LinearMap.toMatrixAlgEquiv_apply]
      exact (LinearMap.congr_fun hL (ρ g (β j))).symm
    simp_rw [he]
    exact coefficient A _ (multi _ (hreg (β j).property)) L
  let P : Matrix ι ι A := fun i j => ⟨fun g => M g i j,regM i j⟩
  let v (g : G) : A →+* k := (Pi.evalRingHom (fun _ : G => k) g).comp A.val.toRingHom
  have evalM (g : G) : (v g).mapMatrix P = M g := rfl
  have hd : IsUnit P.det := by
    apply units
    intro g
    change v g P.det ≠ 0
    rw [RingHom.map_det]
    change (M g).det ≠ 0
    exact ((isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map M)).ne_zero
  have evalInv (g : G) : (v g).mapMatrix P⁻¹ = M g⁻¹ := by
    have he := congrArg (v g).mapMatrix (Matrix.nonsing_inv_mul P hd)
    rw [map_mul,evalM,map_one] at he
    calc
      _ = (v g).mapMatrix P⁻¹ * (M g * M g⁻¹) := by rw [← map_mul]; simp
      _ = _ := by rw [← mul_assoc,he,one_mul]
  have hmem : f ∈ W := by
    apply Submodule.subset_span
    refine ⟨1,?_⟩
    funext x
    change f (x*1) = f x
    simp
  let w : W := ⟨f,hmem⟩
  let res : A := ∑ i : ι, ∑ j : ι, algebraMap k A (β.repr w j * (β i).val 1) * P⁻¹ i j
  have he (g : G) : res.val g = f g⁻¹ := by
    change v g res = _
    simp only [res,map_sum,map_mul]
    have entry (i j : ι) : v g (P⁻¹ i j) = M g⁻¹ i j := congrFun (congrFun (evalInv g) i) j
    simp_rw [entry]
    change (∑ i : ι, ∑ j : ι, (β.repr w j * (β i).val 1) * M g⁻¹ i j) = _
    have coords := LinearMap.toMatrix_mulVec_repr β β (ρ g⁻¹) w
    have coeffs (i : ι) : (β.repr (ρ g⁻¹ w)) i = ∑ j, M g⁻¹ i j * β.repr w j :=
      (congrFun coords i).symm
    have recon := congrArg (fun u : W => u.val 1) (β.sum_repr (ρ g⁻¹ w))
    change (∑ i : ι, (β.repr (ρ g⁻¹ w)) i • β i).val 1 = f (1*g⁻¹) at recon
    simp [Submodule.coe_sum,Finset.sum_apply,coeffs,Finset.sum_mul] at recon
    convert! recon using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (funext he) ▸ res.property

end AffineInv

open AffineInv in
theorem OMA.solution : type_of% @OMA.S_mo_434760.main := by
  intro k _ _ n I
  dsimp only
  rintro ⟨grp,hmul,hinv⟩
  letI : Group (Points I) := grp
  let A := (ev I).range
  let coord (i : Fin n) (x : Points I) := x.val i
  have hcoord (i : Fin n) : coord i ∈ A := by
    refine ⟨X i,?_⟩
    funext x
    change ev I (X i) x = _
    rw [evAt,eval_X]
  have hbi (i : Fin n ⊕ Fin n) : Sep A (fun x y => Sum.elim x.val y.val i) := by
    cases i with
    | inl i => simpa using simple A (⟨coord i,hcoord i⟩ : A) 1
    | inr j => simpa using simple A 1 (⟨coord j,hcoord j⟩ : A)
  have hm (i : Fin n) : Sep A (fun x y => coord i (x*y)) := by
    obtain ⟨p,hp⟩ := hmul i
    have h := evalSep A _ hbi p
    change Sep A (fun x y : Points I => eval (Sum.elim x.val y.val) p) at h
    simpa only [hp] using h
  have hA (f : Points I → k) (hf : f ∈ A) : Sep A (fun x y => f (x*y)) := by
    obtain ⟨p,hp⟩ := hf
    change ev I p = f at hp
    subst f
    simp_rw [evAt]
    exact evalSep A _ hm p
  apply hinv
  intro i
  obtain ⟨p,hp⟩ := invertRegular A hA (regularUnit I) (coord i) (hcoord i)
  refine ⟨p,fun x => ?_⟩
  change ev I p = _ at hp
  rw [← evAt]
  exact congrFun hp x
