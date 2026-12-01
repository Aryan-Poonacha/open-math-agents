import OMAStatements.S_mo_369186

open Polynomial Filter IsUltrametricDist
open scoped Topology
noncomputable section
namespace EulerRoots
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

lemma root_near (f : K[X]) (a : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ‖f.eval a‖ ≤ r * ‖f.derivative.eval a‖) :
    ∃ b : K, f.eval b = 0 ∧ ‖a-b‖ ≤ r := by
  by_contra! hn
  have hsplit := IsAlgClosed.splits f
  suffices hs : (∀ b : K, f.eval b = 0 → r < ‖a-b‖) → r*‖f.derivative.eval a‖ < ‖f.eval a‖ from
    (not_lt_of_ge h) (hs hn)
  clear h hn
  induction hsplit using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨c,rfl⟩|⟨c,rfl⟩
    · intro hc
      by_cases hz : c=0
      · specialize hc a (by simp [hz])
        simp at hc
        linarith
      · simpa using (norm_pos_iff.mpr hz)
    · intro hc
      simpa using hc (-c) (by simp)
  | one => simp
  | mul f g _ _ ihf ihg =>
    intro hfg
    have hf := ihf (fun b hb ↦ hfg b (by simp [hb]))
    have hg := ihg (fun b hb ↦ hfg b (by simp [hb]))
    have fpos : 0 < ‖f.eval a‖ := (mul_nonneg hr (norm_nonneg _)).trans_lt hf
    have gpos : 0 < ‖g.eval a‖ := (mul_nonneg hr (norm_nonneg _)).trans_lt hg
    rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,norm_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_add_le_max _ _) hr)
    rw [mul_max_of_nonneg _ _ hr,norm_mul,norm_mul]
    apply max_lt <;> nlinarith [mul_lt_mul_of_pos_right hf gpos, mul_lt_mul_of_pos_left hg fpos]

def poly (K : Type*) [Field K] : ℕ → K[X]
  | 0 => 1
  | n+1 => poly K n + ((n+1).factorial : K[X]) * X^(n+1)

lemma euler_id (n : ℕ) :
    X^2*(poly K n).derivative + (X-1)*poly K n =
      ((n+1).factorial : K[X])*X^(n+1)-1 := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,derivative_add,derivative_mul]
    simp only [derivative_natCast,zero_mul,zero_add,derivative_pow,Nat.add_sub_cancel]
    rw [Nat.factorial_succ (n+1)]
    push_cast
    simp only [derivative_X,map_add,map_one,map_natCast] at *
    linear_combination ih

lemma at_zero (n : ℕ) : (poly K n).eval 0 = 1 := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp [poly,ih]

lemma deriv_zero (n : ℕ) : (poly K (n+1)).derivative.eval 0 = 1 := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,derivative_add,derivative_mul]
    simp [derivative_pow,ih]

lemma eval_succ (n : ℕ) (a : K) :
    (poly K (n+1)).eval a = (poly K n).eval a + ((n+1).factorial : K)*a^(n+1) := by simp [poly]

lemma eval_sum (n : ℕ) (z : K) :
    (poly K n).eval z = ∑ j ∈ Finset.range (n+1), (j.factorial : K)*z^j := by
  induction n with
  | zero => simp [poly]
  | succ n ih => rw [eval_succ,Finset.sum_range_succ,ih]

lemma power_lip (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1) = (a^n-b^n)*a+b^n*(a-b) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    apply max_le
    · simpa using mul_le_mul ih ha (norm_nonneg _) (norm_nonneg _)
    · simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg b) hb (n := n)) (norm_nonneg (a-b))

lemma poly_lip (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖(poly K n).eval a - (poly K n).eval b‖ ≤ ‖a-b‖ := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [eval_succ,eval_succ,show (poly K n).eval a + _ - ((poly K n).eval b + _) =
      ((poly K n).eval a-(poly K n).eval b) + ((n+1).factorial : K)*(a^(n+1)-b^(n+1)) by ring]
    apply (norm_add_le_max _ _).trans (max_le ih ?_)
    rw [norm_mul]
    simpa using mul_le_mul (norm_natCast_le_one K _) (power_lip a b ha hb (n+1)) (norm_nonneg _) zero_le_one

variable (p : ℕ) [hp : Fact p.Prime]
abbrev Cp := PadicComplex p

lemma pn : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
  rw [← Padic.norm_p (p := p)]
  convert PadicComplex.norm_extends' p (p : Padic p) using 2
  exact (map_natCast (algebraMap (Padic p) (Cp p)) p).symm

lemma factorial_bound (n k : ℕ) (hk : p^k ≤ n) :
    ‖(n.factorial : Cp p)‖ ≤ ((p : ℝ)⁻¹)^k := by
  obtain ⟨s,hs⟩ := Nat.dvd_factorial (pow_pos hp.out.pos k) hk
  rw [hs,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,pn]
  simpa using mul_le_mul_of_nonneg_left (norm_natCast_le_one (Cp p) s) (show 0 ≤ ((p : ℝ)⁻¹)^k by positivity)

lemma factorial_small (n : ℕ) (hn : p ≤ n) : ‖(n.factorial : Cp p)‖ < 1 := by
  have h := factorial_bound p n 1 (by simpa)
  simp only [pow_one] at h
  exact h.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

lemma fact_lim : Tendsto (fun n : ℕ ↦ ‖(n.factorial : Cp p)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hρ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ).eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (p^k)] with n hn
  simpa [Real.dist_eq] using (factorial_bound p n k hn).trans_lt hk

lemma next_root (m : ℕ) (hm : p ≤ m+1) (a : Cp p) (ha : ‖a‖ ≤ 1) (hz : (poly (Cp p) m).eval a = 0) :
    ∃ b : Cp p, ((poly (Cp p) (m+1)).eval b = 0 ∧ ‖b‖ ≤ 1) ∧ ‖a-b‖ ≤ ‖((m+1).factorial : Cp p)‖ := by
  let Q := poly (Cp p) (m+1)
  let r := ‖((m+1).factorial : Cp p)‖
  have hr : r < 1 := factorial_small p _ hm
  have hQ : ‖Q.eval a‖ ≤ r := by
    simp only [Q,eval_succ,hz,zero_add,norm_mul,norm_pow,r]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg a) ha)
  have hsub : ‖a-1‖ ≤ 1 := by
    simpa [sub_eq_add_neg] using (norm_add_le_max a (-1)).trans (max_le ha (by simp))
  have hdiff : ‖a^2*Q.derivative.eval a + 1‖ < 1 := by
    have he := congrArg (Polynomial.eval a) (euler_id (K := Cp p) (m+1))
    simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_natCast] at he
    rw [show a^2*Q.derivative.eval a + 1 = (((m+1+1).factorial : Cp p)*a^(m+1+1)) -
        (a-1)*Q.eval a by dsimp [Q]; linear_combination he,sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_neg,norm_mul,norm_mul,norm_pow]
    apply max_lt
    · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt (factorial_small p _ (by omega))
    · exact (mul_le_of_le_one_left (norm_nonneg _) hsub).trans_lt (hQ.trans_lt hr)
  have he : ‖a^2*Q.derivative.eval a‖ = 1 := by
    have hh := norm_eq_of_add_norm_lt_max (x := a^2*Q.derivative.eval a) (y := 1)
      (hdiff.trans_le (by simp))
    simpa using hh
  have hder : 1 ≤ ‖Q.derivative.eval a‖ := by
    rw [norm_mul,norm_pow] at he
    exact he.symm.le.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha))
  obtain ⟨b,hb,hclose⟩ := root_near Q a (norm_nonneg _) (hQ.trans (le_mul_of_one_le_right (norm_nonneg _) hder))
  refine ⟨b,⟨hb,?_⟩,hclose⟩
  rw [← sub_sub_cancel a b]
  simpa [sub_eq_add_neg] using (norm_add_le_max a (-(a-b))).trans (max_le ha (by rw [norm_neg]; exact hclose.trans hr.le))


def rootSeq (a : Cp p) (hroot : (poly (Cp p) (p+1)).eval a = 0 ∧ ‖a‖ ≤ 1) :
    (n : ℕ) → {x : Cp p // (poly (Cp p) (p+1+n)).eval x = 0 ∧ ‖x‖ ≤ 1}
  | 0 => ⟨a,hroot⟩
  | n+1 =>
    let prev := rootSeq a hroot n
    let H := next_root p (p+1+n) (by omega) prev.val prev.property.2 prev.property.1
    ⟨H.choose,H.choose_spec.1⟩

lemma root_dist (a : Cp p) (ha : (poly (Cp p) (p+1)).eval a = 0 ∧ ‖a‖ ≤ 1) (n : ℕ) :
    dist (rootSeq p a ha (n+1)).val (rootSeq p a ha n).val ≤ ‖((p+1+n+1).factorial : Cp p)‖ := by
  rw [dist_comm,dist_eq_norm]
  let v := rootSeq p a ha n
  exact (next_root p (p+1+n) (by omega) v.val v.property.2 v.property.1).choose_spec.2

end EulerRoots
open EulerRoots

theorem OMA.solution : type_of% @OMA.S_mo_369186.main := by
  intro p hp
  obtain ⟨a,ha,ha'⟩ := root_near (poly (Cp p) (p+1)) 0 zero_le_one (by rw [at_zero,EulerRoots.deriv_zero]; simp)
  have hb : (poly (Cp p) (p+1)).eval a = 0 ∧ ‖a‖ ≤ 1 := ⟨ha,by simpa using ha'⟩
  let u (n : ℕ) := (rootSeq p a hb n).val
  have hbound n := (rootSeq p a hb n).property
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((fact_lim p).eventually (gt_mem_nhds hε))
    refine ⟨N,?_⟩
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simpa using hε
    | succ n hn ih =>
      apply (_root_.dist_triangle_max (u (n+1)) (u n) (u N)).trans_lt
      exact max_lt ((root_dist p a hb n).trans_lt (hN _ (by omega))) ih
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hu : ‖z‖ ≤ 1 := le_of_tendsto' hz.norm (fun n ↦ (hbound n).2)
  refine ⟨z,(pow_le_one₀ (norm_nonneg _) hu).trans_lt (by exact_mod_cast hp.out.one_lt),?_⟩
  apply (tendsto_add_atTop_iff_nat (p+1+1)).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn
  rw [show n+(p+1+1) = (p+1+n)+1 by omega,← EulerRoots.eval_sum,dist_zero_right]
  have h := poly_lip z (u n) hu (hbound n).2 (p+1+n)
  rw [show (poly (Cp p) (p+1+n)).eval (u n) = 0 from (hbound n).1,sub_zero] at h
  exact h.trans_lt (by rw [dist_comm,dist_eq_norm] at hn; exact hn)

end
