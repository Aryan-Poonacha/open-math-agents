import OMAStatements.S_mo_337777

open Polynomial Function
open scoped Polynomial
namespace OMA.S_mo_337777

private theorem sep_example {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (t : K) (ht : t ≠ 0) :
    (X^(p^2) * (X-1) - C t : K[X]).Separable := by
  have hd : derivative (X^(p^2) * (X-1) - C t : K[X]) = X^(p^2) := by
    simp [derivative_mul,derivative_X_pow]
  apply (separable_def' _).mpr
  refine ⟨-C t⁻¹, C t⁻¹ * (X-1),?_⟩
  rw [hd]
  have hi : C t⁻¹ * C t = (1 : K[X]) := by rw [← C_mul,inv_mul_cancel₀ ht,C_1]
  linear_combination hi

private theorem reciprocal_eq {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
    {x r : L} (h : x^(p^2)*(x-1) = r^(p^2)*(r-1)) (hne : x ≠ r) :
    r^(p^2) * ((x-r)⁻¹)^(p^2) + (r-1)*(x-r)⁻¹ + 1 = 0 := by
  let z := x-r
  have hn : z ≠ 0 := sub_ne_zero.mpr hne
  have hx : x = r+z := by dsimp [z]; ring
  rw [hx,add_pow_char_pow] at h
  change r^(p^2) * (z⁻¹)^(p^2) + (r-1)*z⁻¹ + 1 = 0
  rw [inv_pow]
  field_simp [hn]
  linear_combination h

private theorem fixed_by_constants {k L : Type*} [Field k] [IsAlgClosed k] [Field L]
    (ι : k →+* L) (s : L →+* L) (hs : ∀ y, s (ι y) = ι y)
    {q : ℕ} (hq : 1 < q) {a : L} (ha : a^q = a) : s a = a := by
  let P : k[X] := X^q-X
  have hm : P.Monic := monic_X_pow_sub (by simpa using hq)
  have hr : (P.map ι).IsRoot a := by simp [P,IsRoot,ha]
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hm.ne_zero hr
  exact hs y

private theorem affine_obstruction {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    (s : L →+* L) (fixed : ∀ a : L, a^(p^2) = a → s a = a)
    (A B : L) (hA : A ≠ 0) (v : ZMod (p^2) → L) (hv : Injective v)
    (he : ∀ j, A*(v j)^(p^2)+B*v j+1 = 0) (hs : ∀ j, s (v j) = v (j+1)) : False := by
  let q := p^2
  have hp1 := hp.out.one_lt
  have hp0 := hp.out.pos
  have hqp : p < q := by dsimp [q]; nlinarith
  have hq : 1 < q := hp1.trans hqp
  let : Fact (1 < p^2) := ⟨hq⟩
  let u (n : ℕ) := v (n : ZMod (p^2))
  have hu (n : ℕ) : s (u n) = u (n+1) := by simpa [u] using hs (n:ZMod (p^2))
  let D (n : ℕ) := u (n+1) - u n
  have hD (n : ℕ) : s (D n) = D (n+1) := by simp only [D,map_sub,hu]
  have hD0 : D 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    apply hv.ne
    simp only [Nat.zero_add,Nat.cast_one,Nat.cast_zero]
    intro hh
    have hdiv : p^2 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 _).mp (by rw [Nat.cast_one]; exact hh)
    exact (not_le.mpr hq) (Nat.le_of_dvd Nat.zero_lt_one hdiv)
  let c := -B/A
  have hlin (n : ℕ) : (D n)^q = c * D n := by
    change (u (n+1)-u n)^(p^2) = (-B/A)*(u (n+1)-u n)
    rw [sub_pow_char_pow]
    field_simp [hA]
    linear_combination (he ((n+1 : ℕ):ZMod (p^2))) - (he (n:ZMod (p^2)))
  have hc : c ≠ 0 := by
    intro h
    have hn := hlin 0
    rw [h,zero_mul] at hn
    exact pow_ne_zero q hD0 hn
  let a := D 1 / D 0
  have ha : a^q = a := by
    dsimp only [a]
    rw [div_pow,hlin,hlin,mul_div_mul_left _ _ hc]
  have hsa := fixed a ha
  have hrec (n : ℕ) : D (n+1) = a * D n := by
    induction n with
    | zero => exact (div_mul_cancel₀ _ hD0).symm
    | succ n ih =>
      simpa only [map_mul,hD,hsa] using congrArg s ih
  have hpow (n : ℕ) : D n = a^n * D 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hrec,ih,pow_succ]; ring
  have hper (n : ℕ) : u (q+n) = u n := by simp [u,q]
  have hperD : D q = D 0 := by
    change u (q+1) - u q = u (0+1) - u 0
    rw [hper,show u q = u 0 by simpa using hper 0]
  have ha1 : a^q = 1 := by
    apply (mul_left_inj' hD0).mp
    rw [← hpow,one_mul,hperD]
  have hone : a = 1 := ha.symm.trans ha1
  have huform (n : ℕ) : u n = u 0 + (n:L)*D 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hpow n
      rw [hone,one_pow,one_mul] at hh
      change u (n+1)-u n = D 0 at hh
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← ih]
      exact sub_eq_iff_eq_add'.mp hh
  have hret : u p = u 0 := by simpa [CharP.cast_eq_zero L p] using huform p
  have hcast : (p : ZMod (p^2)) = 0 := by simpa only [Nat.cast_zero] using hv hret
  exact (not_le.mpr hqp) (Nat.le_of_dvd hp0 ((ZMod.natCast_eq_zero_iff ..).mp hcast))

end OMA.S_mo_337777

namespace OMA.S_mo_337777

private theorem no_wild_cycle {k K L : Type*} [Field k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra K L] (ι : k →+* K)
    (p : ℕ) [Fact p.Prime] [CharP L p] (s : L ≃ₐ[K] L)
    (t : L) (ht : t ≠ 0) (r : L) (hr : r^(p^2)*(r-1) = t) (hfix : s r = r)
    (x : ZMod (p^2) → L) (hinj : Injective x) (hdist : ∀ j, x j ≠ r)
    (hroot : ∀ j, (x j)^(p^2)*(x j-1) = t) (hstep : ∀ j, s (x j) = x (j+1)) : False := by
  have hp0 := (Fact.out : p.Prime).pos
  have hp1 := (Fact.out : p.Prime).one_lt
  have hq : 1 < p^2 := by nlinarith
  have hr0 : r ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by positivity : p^2 ≠ 0),zero_mul] at hr
    exact ht hr.symm
  apply affine_obstruction p s.toRingHom (fun a ha =>
    fixed_by_constants ((algebraMap K L).comp ι) s.toRingHom
      (fun c => s.commutes (ι c)) hq ha) (r^(p^2)) (r-1) (pow_ne_zero _ hr0)
      (fun j => (x j - r)⁻¹)
  · intro i j he
    apply hinj
    simpa using he
  · exact fun j => reciprocal_eq p ((hroot j).trans hr.symm) (hdist j)
  · intro j
    change s ((x j-r)⁻¹) = _
    rw [map_inv₀,map_sub,hfix,hstep]

end OMA.S_mo_337777

open OMA.S_mo_337777 in
theorem OMA.solution : type_of% @OMA.S_mo_337777.main := by
  classical
  intro k _ _ p hp _
  let K := LaurentSeries k
  let T : K := HahnSeries.single (1:ℤ) (1:k)
  have hT : T ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let a : Fin 2 → k := ![0,1]
  let e : Fin 2 → ℕ := ![p^2,1]
  have haa : Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have he (i : Fin 2) : 0 < e i := by
    fin_cases i <;> simp [e,Nat.Prime.pos hp.out]
  refine ⟨2,a,e,haa,he,?_⟩
  let F := equation a e
  let L := F.SplittingField
  have hpoly : F = X^(p^2)*(X-1) - C T := by
    simp [F,equation,a,e,Fin.prod_univ_two,T]
  let : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  let : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  constructor
  · change F.Separable
    rw [hpoly]
    exact sep_example p T hT
  intro V _ ⟨s,_,b,hb⟩
  let r : L := (b ⟨1,0⟩).val
  let x (j : ZMod (p^2)) : L := (b ⟨0,j⟩).val
  have rootEq (z : {z : L // aeval z F = 0}) :
      (z.val)^(p^2)*(z.val-1) = algebraMap K L T := by
    have hz := (congrArg (aeval z.val : K[X] → L) hpoly.symm).trans z.property
    simpa [sub_eq_zero] using hz
  apply no_wild_cycle (algebraMap k K) p s.val (algebraMap K L T)
    ((algebraMap K L).injective.ne hT |>.trans_eq (map_zero _)) r (rootEq _)
    (by
      have hzero : (0 : ZMod (e 1))+1 = 0 := (Subsingleton.elim _ _ : (0 : ZMod 1)+1=0)
      simpa only [hzero,r] using hb 1 0) x
  · intro i j hij
    have hh := b.injective (Subtype.ext hij)
    exact eq_of_heq (Sigma.mk.inj hh).2
  · intro j hj
    have hh := b.injective (Subtype.ext hj)
    have hh' := congrArg Sigma.fst hh
    exact (by decide : (0 : Fin 2) ≠ 1) hh'
  · exact fun j => rootEq _
  · exact fun j => hb 0 j
