import OMAStatements.S_mo_437155

open Polynomial Module

namespace OMA.S_mo_437155.Proof

-- Two positive real radicals whose sum is rational must both be rational.
theorem rational_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s u v : ℚ)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
    (sum : a+b = (s:ℝ)) (left : a^i = (u:ℝ)) (right : b^j = (v:ℝ)) :
    ∃ A B : ℚ, (A:ℝ)=a ∧ (B:ℝ)=b := by
  have l : (a:ℂ)^i = (u:ℂ) := by exact_mod_cast left
  have r : ((s:ℂ)-(a:ℂ))^j = (v:ℂ) := by
    exact_mod_cast (show ((s:ℝ)-a)^j = (v:ℝ) by rw [← sum]; simpa using right)
  have integral : IsIntegral ℚ (a:ℂ) := (IsIntegral.pow_iff hi).mp (l ▸ isIntegral_algebraMap)
  have mem : (a:ℂ) ∈ (⊥ : Subalgebra ℚ ℂ) := by
    by_contra outside
    obtain ⟨z,ne,conj⟩ := (notMem_iff_exists_ne_and_isConjRoot
      (minpoly.irreducible integral).separable (IsAlgClosed.splits _)).mp outside
    have same (P : ℚ[X]) (hp : aeval (a:ℂ) P = 0) : aeval z P = 0 := by
      obtain ⟨g,rfl⟩ := minpoly.dvd ℚ (a:ℂ) hp
      rw [map_mul,conj.aeval_eq_zero,zero_mul]
    have zl : z^i = (u:ℂ) := by
      have h := same (X^i-C u) (by simp [l])
      simpa [sub_eq_zero] using h
    have zr : ((s:ℂ)-z)^j = (v:ℂ) := by
      have h := same ((C s-X)^j-C v) (by simp [r])
      simpa [sub_eq_zero] using h
    have normEq (w : ℂ) (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 0 < k) (eq : w^k=(t:ℂ)^k) :
        ‖w‖ = t := by
      apply (pow_left_inj₀ (norm_nonneg _) ht.le hk.ne').mp
      simpa [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using congrArg norm eq
    have n1 := normEq z a ha i hi (zl.trans l.symm)
    have nb : (b:ℂ)^j = (v:ℂ) := by exact_mod_cast right
    have n2 := normEq ((s:ℂ)-z) b hb j hj (zr.trans nb.symm)
    have sq1 := Complex.sq_norm z
    have sq2 := Complex.sq_norm ((s:ℂ)-z)
    rw [n1,Complex.normSq_apply] at sq1
    rw [n2,Complex.normSq_apply] at sq2
    simp only [Complex.sub_re,Complex.sub_im,Complex.ratCast_re,Complex.ratCast_im,zero_sub] at sq2
    rw [← sum] at sq2
    have e : (a+b)*(z.re-a) = 0 := by nlinarith only [sq1,sq2]
    have re : z.re = a := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
    have im : z.im = 0 := by rw [re] at sq1; nlinarith
    exact ne (Complex.ext (by simp [re]) (by simp [im]))
  obtain ⟨A,hA⟩ := Algebra.mem_bot.mp mem
  have e : (A:ℝ)=a := by exact_mod_cast (show (A:ℂ)=(a:ℂ) from hA)
  exact ⟨A,s-A,e,by push_cast; linarith⟩

theorem cleared (m : ℕ) (hm : 0 < m) (x : ℚ) (hx : 0 ≤ x) :
    ((m:ℝ)^(x:ℝ))^x.den = ((m:ℝ)^x.num.toNat) := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  have h : (x:ℝ) * (x.den:ℝ) = (x.num:ℝ) := by exact_mod_cast x.mul_den_eq_num
  rw [h,← Real.rpow_natCast]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)).symm

def den (m : ℕ) := padicValNat m.minFac m

theorem den_ne (m : ℕ) (hm : 1 < m) : den m ≠ 0 := by
  intro h
  obtain h|h|h := padicValNat.eq_zero_iff.mp h
  · exact (Nat.minFac_prime (by omega : m ≠ 1)).ne_one h
  · omega
  · exact h (Nat.minFac_dvd m)

theorem coord (m : ℕ) (hm : 1 < m) (x A : ℚ) (hx : 0 ≤ x)
    (hA : (A:ℝ)=(m:ℝ)^(x:ℝ)) : ∃ k : ℤ, x = k * ((den m:ℚ)⁻¹) := by
  let p := m.minFac
  let : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have powR := cleared m (by omega) x hx
  rw [← hA] at powR
  have eq : A^x.den = (m:ℚ)^x.num.toNat := by exact_mod_cast powR
  have val := congrArg (padicValRat p) eq
  simp only [padicValRat.pow,← padicValRat_of_nat] at val
  change (x.den:ℤ)*padicValRat p A = (x.num.toNat:ℤ)*(den m:ℤ) at val
  rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)] at val
  refine ⟨padicValRat p A,?_⟩
  rw [← div_eq_mul_inv,eq_div_iff (by exact_mod_cast den_ne m hm)]
  have hv : (x.den:ℚ)*(padicValRat p A:ℚ) = (x.num:ℚ)*(den m:ℚ) := by exact_mod_cast val
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  apply mul_right_cancel₀ hd
  calc
    x * (den m:ℚ) * x.den = (x*x.den)*(den m:ℚ) := by ring
    _ = _ := by rw [x.mul_den_eq_num,← hv]; ring

end OMA.S_mo_437155.Proof

open OMA.S_mo_437155.Proof

theorem OMA.solution : type_of% @OMA.S_mo_437155.main := by
  intro m n hm hn
  lift m to ℕ using (by omega : 0 ≤ m)
  lift n to ℕ using (by omega : 0 ≤ n)
  have hp : 1 < m := by exact_mod_cast hm
  have hq : 1 < n := by exact_mod_cast hn
  let unit (d : ℕ) (h : 1 < d) := Units.mk0 ((den d:ℚ)⁻¹) (inv_ne_zero (by exact_mod_cast den_ne d h))
  let scale : Fin 2 → ℚˣ := ![unit m hp,unit n hq]
  refine ⟨0,(Basis.finTwoProd ℚ).unitsSMul scale,?_⟩
  intro x y hx hy hk
  obtain ⟨k,eq⟩ := hk
  let a := (m:ℝ)^(x:ℝ)
  let b := (n:ℝ)^(y:ℝ)
  let s : ℚ := ((m:ℚ)*n+1)*k
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hs : a+b=(s:ℝ) := by simpa [a,b,s] using eq
  obtain ⟨A,B,hA,hB⟩ := rational_pair ha hb s ((m:ℚ)^x.num.toNat) ((n:ℚ)^y.num.toNat)
    x.den y.den x.den_pos y.den_pos hs
    (by simpa [a] using cleared m (by omega) x hx) (by simpa [b] using cleared n (by omega) y hy)
  obtain ⟨i,hi⟩ := coord m hp x A hx hA
  obtain ⟨j,hj⟩ := coord n hq y B hy hB
  refine ⟨i,j,?_⟩
  ext <;> simp [Basis.unitsSMul_apply,scale,unit,zsmul_eq_mul,hi,hj]
