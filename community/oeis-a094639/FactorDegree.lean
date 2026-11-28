import Mathlib

/-!
For Zhi-Wei Sun's conjecture at https://oeis.org/A094639,
I show that at n = 2^(p-1)-1, where p is an odd prime, every rational
polynomial divisor has degree divisible by p. The Catalan-square polynomial
reduces modulo two to the divided absolute trace polynomial. This uses the
absolute-trace observation already recorded by eliayousf on Left to Solve.
The result gives a necessary condition for a factorization.
-/

namespace CatalanSquare

theorem choose_catalan (n : ℕ) : (2*n+1).choose n = (2*n+1)*catalan n := by
  have ha := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n = n+1 by omega, ← Nat.centralBinom_eq_two_mul_choose,
      ← succ_mul_catalan_eq_centralBinom] at ha
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n+1) (by simpa [mul_assoc,mul_comm,mul_left_comm] using ha.symm)

theorem catalan_mod_two (n : ℕ) : catalan n % 2 = (2*n+1).choose n % 2 := by
  rw [choose_catalan, Nat.mul_mod]
  simp

theorem catalan_even_index {k : ℕ} (hk : 0 < k) : catalan (2*k) % 2 = 0 := by
  rw [catalan_mod_two]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2*(2*k)+1) (k:=2*k) (p:=2)
  have ha : 2 ∣ (2*k).choose k := Nat.two_dvd_centralBinom_of_one_le hk
  simpa [show (2*(2*k)+1)/2=2*k by omega, Nat.ModEq, Nat.mul_mod, Nat.mod_eq_zero_of_dvd ha] using h

theorem catalan_odd_index (k : ℕ) : catalan (2*k+1) % 2 = catalan k % 2 := by
  rw [catalan_mod_two (2*k+1), catalan_mod_two k]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2*(2*k+1)+1) (k:=2*k+1) (p:=2)
  simpa [show (2*(2*k+1)+1)/2=2*k+1 by omega, show (2*k+1)/2=k by omega, Nat.ModEq] using h

theorem catalan_odd_iff (n : ℕ) : catalan n % 2 = 1 ↔ ∃ j : ℕ, n+1=2^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k,hk|hk⟩
    · subst n
      rcases eq_or_ne k 0 with rfl|hne
      · simp [catalan_zero]; exact ⟨0, by simp⟩
      · rw [catalan_even_index (Nat.pos_of_ne_zero hne)]
        constructor
        · omega
        · rintro ⟨j,hj⟩; cases j with
          | zero => simp at hj; omega
          | succ j => rw [pow_succ] at hj; omega
    · subst n
      rw [catalan_odd_index, ih k (by omega)]
      constructor
      · rintro ⟨j,h⟩
        exact ⟨j+1, by rw [pow_succ, ← h]; omega⟩
      · rintro ⟨j,h⟩; cases j with
        | zero => simp at h
        | succ j => exact ⟨j, by rw [pow_succ] at h; omega⟩

end CatalanSquare

open Polynomial

namespace CatalanSquare

abbrev F := ZMod 2

/-- The absolute trace polynomial in characteristic two, divided by X. -/
noncomputable def traceQuot : ℕ → F[X]
  | 0 => 0
  | k+1 => X * (traceQuot k)^2 + 1

theorem trace_eq (k : ℕ) :
    (X * traceQuot k)^2 + X * traceQuot k = X^(2^k) + X := by
  induction k with
  | zero => simp [traceQuot, CharTwo.add_self_eq_zero]
  | succ k ih =>
    have h := congrArg (fun z : F[X] => z^2) ih
    have twice (z : F[X]) : z + z = 0 := by
      rw [← two_mul, show (2 : F[X]) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
    have addSq (a b : F[X]) : (a+b)^2 = a^2+b^2 := by
      simpa using add_pow_char a b 2
    simp only [addSq] at h
    rw [traceQuot, pow_succ 2, pow_mul]
    calc
      _ = ((X * traceQuot k)^2 + X)^2 + ((X * traceQuot k)^2 + X) := by ring
      _ = ((X * traceQuot k)^2)^2 + (X * traceQuot k)^2 + X^2 + X := by rw [addSq]; ring
      _ = _ := by rw [h]; linear_combination twice (X^2 : F[X])

theorem at_one (k : ℕ) : eval 1 (traceQuot k) = (k : F) := by
  induction k with
  | zero => simp [traceQuot]
  | succ k ih =>
    simp [traceQuot, ih, ZMod.pow_card]

theorem at_zero (k : ℕ) : eval 0 (traceQuot (k+1)) = 1 := by simp [traceQuot]

/-- Every irreducible factor of the divided trace polynomial for an odd prime
trace length has exactly that degree. -/
theorem trace_factor_degree {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2)
    {f : F[X]} (hf : Irreducible f) (hd : f ∣ traceQuot p) : f.natDegree = p := by
  have hchar : ∀ z : F[X], -z = z := fun z => CharTwo.neg_eq z
  have hdiv : f ∣ X^(2^p) - X := by
    rw [sub_eq_add_neg, hchar, ← trace_eq]
    have hh : f ∣ X * traceQuot p := dvd_mul_of_dvd_right hd X
    exact dvd_add (dvd_pow hh (by decide : 2 ≠ 0)) hh
  have hn := hf.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n:=p)
  rw [Nat.card_eq_fintype_card, ZMod.card] at hn
  rcases (Nat.dvd_prime hp).mp (hn hdiv) with hone | heq
  · have hd1 := (hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=1)).mp (hone ▸ dvd_rfl)
    rw [Nat.card_eq_fintype_card, ZMod.card, pow_one, show X^2-X = X*(X-1 : F[X]) by ring] at hd1
    rcases hf.prime.dvd_mul.mp hd1 with hx | hx
    · have h := (hf.associated_of_dvd irreducible_X hx).dvd_iff_dvd_left.mp hd
      have v := eval_dvd (x:=0) h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      simp [at_zero] at v
    · have h := (hf.associated_of_dvd (irreducible_X_sub_C (1 : F)) (by simpa using hx)).dvd_iff_dvd_left.mp hd
      have v := eval_dvd (x:=1) h
      simp [at_one, ZMod.natCast_eq_zero_iff] at v
      exact (hne (hp.eq_two_or_odd.resolve_right (by omega))).elim
  · exact heq

end CatalanSquare
namespace CatalanSquare
open Polynomial

noncomputable def catalanMod (n : ℕ) : F[X] :=
  ∑ k ∈ Finset.range (n+1), C ((catalan k : F)^2) * X^k

theorem coeff_catalanMod (n k : ℕ) :
    (catalanMod n).coeff k = if k ≤ n then (catalan k : F)^2 else 0 := by
  classical
  simp [catalanMod, finsetSum_coeff, coeff_X_pow, mul_ite, Finset.sum_ite_eq]

theorem traceQuot_succ (k : ℕ) : traceQuot (k+1) = traceQuot k + X^(2^k-1) := by
  refine mul_left_cancel₀ (X_ne_zero (R:=F)) ?_
  have h : 0 < 2^k := pow_pos (by decide) _
  rw [mul_add, ← pow_succ', show 2^k-1+1 = 2^k by omega]
  have hi := trace_eq k
  rw [traceQuot]
  linear_combination hi + CharTwo.add_self_eq_zero (X : F[X]) - CharTwo.add_self_eq_zero (X * traceQuot k) 

theorem coeff_traceQuot (k i : ℕ) : (traceQuot k).coeff i =
    if ∃ j < k, i+1=2^j then 1 else 0 := by
  classical
  induction k with
  | zero => simp [traceQuot]
  | succ k ih =>
    rw [traceQuot_succ, coeff_add, ih, coeff_X_pow]
    have hpos : 0 < 2^k := pow_pos (by decide) _
    by_cases hk : i+1 = 2^k
    · have he : ∃ j < k+1, i+1=2^j := ⟨k,by omega,hk⟩
      have hn : ¬ ∃ j < k, i+1=2^j := by
        rintro ⟨j,hj,h⟩
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
        omega
      rw [if_pos he, if_neg hn, if_pos (show i=2^k-1 by omega), zero_add]
    · have hi : i ≠ 2^k-1 := by omega
      have he : (∃ j < k+1, i+1=2^j) ↔ ∃ j < k, i+1=2^j := by
        constructor
        · rintro ⟨j,hj,h⟩
          have hne : j≠k := fun heq => hk (heq ▸ h)
          exact ⟨j,by omega,h⟩
        · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
      simp only [he, if_neg hi, add_zero]

theorem catalanMod_dyadic (k : ℕ) : catalanMod (2^k-1) = traceQuot (k+1) := by
  classical
  ext i
  rw [coeff_catalanMod,coeff_traceQuot]
  have hpos : 0 < 2^k := pow_pos (by decide) _
  by_cases h : ∃ j < k+1, i+1=2^j
  · obtain ⟨j,hj,hpow⟩ := h
    have hcat := (catalan_odd_iff i).mpr ⟨j,hpow⟩
    have hu : (catalan i : F) = 1 := by
      rw [← ZMod.natCast_mod (catalan i), hcat]; rfl
    have hle := Nat.pow_le_pow_right (by decide : 0<2) (show j≤k by omega)
    rw [if_pos (show i≤2^k-1 by omega), if_pos (show ∃ j < k+1, i+1=2^j from ⟨j,hj,hpow⟩), hu, one_pow]
  · rw [if_neg h]
    split_ifs with hle
    · have hn : ¬ ∃ j : ℕ, i+1=2^j := by
        rintro ⟨j,hj⟩
        by_cases h' : j≤k
        · exact h ⟨j,by omega,hj⟩
        · have := Nat.pow_lt_pow_right (by decide : 1<2) (show k<j by omega)
          omega
      have hh := mt (catalan_odd_iff i).mp hn
      have hm := Nat.mod_lt (catalan i) (by decide : 0<2)
      rw [← ZMod.natCast_mod (catalan i), show catalan i%2 = 0 by omega]
      norm_num
    · rfl
end CatalanSquare
namespace CatalanSquare
open Polynomial

/-- Restriction on the degree of every factor, including composite factors. -/
theorem divisor_degree {p : ℕ} (hp : p.Prime) (hne : p≠2) (g : F[X])
    (hd : g ∣ catalanMod (2^(p-1)-1)) : p ∣ g.natDegree := by
  rw [catalanMod_dyadic, Nat.sub_add_cancel hp.pos] at hd
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    have hdi : i ∣ traceQuot p := dvd_trans (dvd_mul_right ..) hd
    have hda : a ∣ traceQuot p := dvd_trans (dvd_mul_left ..) hd
    rw [natDegree_mul hi.ne_zero ha, trace_factor_degree hp hne hi hdi]
    exact dvd_add (dvd_refl p) (ih hda)

noncomputable def catalanIntPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n+1), C ((catalan k : ℤ)^2) * X^k

theorem map_catalanIntPoly (n : ℕ) :
    (catalanIntPoly n).map (Int.castRingHom F) = catalanMod n := by
  unfold catalanIntPoly catalanMod
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, _root_.map_pow, map_natCast, Polynomial.map_natCast]

theorem leading_not_zero (p : ℕ) (n : ℕ) (hn : n=2^(p-1)-1) :
    (catalanIntPoly n).natDegree = ((catalanIntPoly n).map (Int.castRingHom F)).natDegree := by
  have ha : n+1=2^(p-1) := by
    have hpos : 0<2^(p-1) := pow_pos (by decide) _
    omega
  have hm := (catalan_odd_iff n).mpr ⟨p-1,ha⟩
  have hcat : (catalan n:F)=1 := by rw [← ZMod.natCast_mod (catalan n),hm]; rfl
  have hdeg : (catalanIntPoly n).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold catalanIntPoly
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [coeff_C_mul,coeff_X_pow,if_neg (by have := Finset.mem_range.mp hk; omega),mul_zero]
  have hdeg' : n ≤ (catalanMod n).natDegree := le_natDegree_of_ne_zero (by simp [coeff_catalanMod,hcat])
  have hmap := natDegree_map_le (p:=catalanIntPoly n) (f:=Int.castRingHom F)
  rw [map_catalanIntPoly] at hmap ⊢
  omega

/-- At these cutoffs even the degree of every integer factor of the original
Catalan-square sum is divisible by p. Gauss's lemma gives the same over Q. -/
theorem integer_factor_degree {p : ℕ} (hp : p.Prime) (hne : p≠2) {g : ℤ[X]}
    (hd : g ∣ catalanIntPoly (2^(p-1)-1)) : p ∣ g.natDegree := by
  let n := 2^(p-1)-1
  let φ := Int.castRingHom F
  obtain ⟨h,hgh⟩ := hd
  have hm := leading_not_zero p n rfl
  have hcg : (catalanMod n).coeff 0 = 1 := by simp [coeff_catalanMod]
  have hnn : (catalanMod n) ≠ 0 := by intro hh; simp [hh] at hcg
  have hzero : (g*h).map φ ≠ 0 := by simpa [← hgh, φ, map_catalanIntPoly, n] using hnn
  have hnon : g*h ≠ 0 := by intro h; simp [h] at hzero
  change (catalanIntPoly n).natDegree = ((catalanIntPoly n).map φ).natDegree at hm
  rw [show catalanIntPoly n = g*h from hgh] at hm
  rw [Polynomial.map_mul] at hzero hm
  rw [natDegree_mul (left_ne_zero_of_mul hnon) (right_ne_zero_of_mul hnon),
      natDegree_mul (left_ne_zero_of_mul hzero) (right_ne_zero_of_mul hzero)] at hm
  have h1 := natDegree_map_le (p:=g) (f:=φ)
  have h2 := natDegree_map_le (p:=h) (f:=φ)
  have ha : (g.map φ).natDegree = g.natDegree := by omega
  rw [← ha]
  apply divisor_degree hp hne
  rw [← map_catalanIntPoly,hgh,Polynomial.map_mul]
  exact dvd_mul_right .. 

end CatalanSquare
namespace CatalanSquare
open Polynomial

/-- Every rational-polynomial divisor of Sun's specific Catalan-square
truncation has degree divisible by p. -/
theorem rational_factor_degree {p : ℕ} (hp : p.Prime) (hne : p≠2) {g : ℚ[X]}
    (hd : g ∣ ∑ k ∈ Finset.range (2^(p-1)-1+1), C ((catalan k : ℚ)^2)*X^k) :
    p ∣ g.natDegree := by
  let n := 2^(p-1)-1
  let φ := Int.castRingHom ℚ
  have hh : g ∣ (catalanIntPoly n).map φ := by
    unfold catalanIntPoly
    rw [Polynomial.map_sum]
    simpa [φ,n,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast] using hd
  let t := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨b,hb,hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ht : t.map φ = b • g := hb'
  have hdeg : t.natDegree = g.natDegree := by
    rw [← natDegree_map_eq_of_injective (f:=φ) (by exact Int.cast_injective) t,
      ht,natDegree_smul g hb0]
  have hdiv : t.map φ ∣ (catalanIntPoly n).map φ := by
    rw [ht,zsmul_eq_mul]
    have hc : (b:ℚ) ≠ 0 := by exact_mod_cast hb0
    have he : (b : ℚ[X]) = C (b:ℚ) := by simp
    rw [he,C_mul_dvd hc]
    exact hh
  have hprim : t.primPart ∣ catalanIntPoly n :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ t.isPrimitive_primPart).mpr
      ((Polynomial.map_dvd φ t.primPart_dvd).trans hdiv)
  have := integer_factor_degree hp hne hprim
  simpa [natDegree_primPart,hdeg] using this

end CatalanSquare
