import OMAStatements.S_oeis_a397621
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

open Polynomial OMA.S_oeis_a397621
namespace PascalComplexity

lemma fresh (a : ℕ) : (1+X : Polynomial (ZMod 2))^(2^a) = 1+X^(2^a) := by
  simpa using add_pow_char_pow (1 : Polynomial (ZMod 2)) X 2 a

lemma degree_bound (s : ℕ) : ((1+X : Polynomial (ZMod 2))^s).natDegree ≤ s := by
  calc
    _ ≤ s*(1+X : Polynomial (ZMod 2)).natDegree := natDegree_pow_le
    _ ≤ s*1 := Nat.mul_le_mul_left s (by apply natDegree_add_le_of_degree_le <;> simp)
    _ = _ := Nat.mul_one s

end PascalComplexity

open PascalComplexity

theorem OMA.solution : type_of% @OMA.S_oeis_a397621.main := by
  intro n hn
  let h := 2^n.log2
  let s := n-h
  let d := 2^(n.log2+1)-n
  have hle : h ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp le_rfl
  have hlt : n < 2^(n.log2+1) := by
    by_contra! hf
    have := (Nat.le_log2 (by omega : n ≠ 0)).mpr hf
    omega
  have he : 2^(n.log2+1)=2*h := by simp [h,pow_succ,Nat.mul_comm]
  have hs : h+s=n := by dsimp [s]; omega
  have hd : d+n=2^(n.log2+1) := by dsimp [d]; omega
  have hdp : 0<d := by dsimp [d]; omega
  change IsLeast {L : ℕ | RecurrenceOrder n L} d
  constructor
  · refine ⟨(1+X)^d, ?_, degree_bound d, ?_⟩
    · simp [coeff_zero_eq_eval_zero]
    · intro j hj hjn
      rw [←pow_add, hd, fresh, coeff_add, coeff_one, coeff_X_pow]
      have hj0 : j≠0 := by omega
      have hjp : j≠2^(n.log2+1) := by omega
      simp [hj0,hjp]
  · intro L hL
    obtain ⟨Q,hq,hdeg,hzero⟩ := hL
    by_contra! hsmall
    have hLh : L≤h := by omega
    have zero := hzero h hLh hle
    let U := Q*(1+X)^s
    have hu : U.natDegree<h := by
      have hb := @natDegree_mul_le (ZMod 2) _ Q ((1+X)^s)
      have hw := degree_bound s
      dsimp [U]; omega
    have hu0 : U.coeff 0=1 := by
      simpa [U,coeff_zero_eq_eval_zero] using (show Q.eval 0 = 1 by simpa [coeff_zero_eq_eval_zero] using hq)
    have factor : Q * (1+X)^n = U + U * X^h := by
      rw [←hs, add_comm h s, pow_add, show (1+X : Polynomial (ZMod 2))^h = 1+X^h from fresh _]
      dsimp [U]
      ring
    rw [factor, coeff_add, coeff_eq_zero_of_natDegree_lt hu, zero_add] at zero
    have hm := coeff_mul_X_pow U h 0
    simp only [zero_add] at hm
    rw [hm,hu0] at zero
    exact one_ne_zero zero
