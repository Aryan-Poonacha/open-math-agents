import OMAStatements.S_mo_313863

open Finset Filter OMA.S_mo_313863
open scoped Topology
namespace Percol313863

def wt (N : ℕ) (q : ℝ) (s : ℕ) := (N.choose s : ℝ)*q^s*(1-q)^(N-s)

theorem mass (N : ℕ) (q : ℝ) : ∑ s ∈ range (N+1), wt N q s = 1 := by
  have h := add_pow q (1-q) N
  simp only [show q+(1-q)=1 by ring, one_pow] at h
  simpa [wt, mul_assoc,mul_comm,mul_left_comm] using h.symm

theorem mass_pos (N : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (s : ℕ) : 0 ≤ wt N q s := by
  unfold wt
  have := hq.1
  have := sub_nonneg.mpr hq.2
  positivity

private theorem firstMoment (N : ℕ) (q : ℝ) :
    ∑ s ∈ range (N+1), wt N q s * s = N*q := by
  cases N with
  | zero => simp [wt]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,add_zero]
    calc
      _ = ∑ s ∈ range (n+1), ((n:ℝ)+1)*q*wt n q s := by
        apply sum_congr rfl
        intro s _
        have h : ((n:ℝ)+1)*(n.choose s : ℝ) = ((n+1).choose (s+1) : ℝ)*((s:ℝ)+1) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n s
        simp only [wt,Nat.cast_succ,pow_succ,Nat.succ_sub_succ_eq_sub]
        linear_combination -(q^s*q*(1-q)^(n-s))*h
      _ = _ := by rw [← mul_sum, mass]; simp

private theorem invMoment (N : ℕ) {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) :
    (∑ s ∈ range (N+1), wt N q s / (s+1)) ≤ 1/(((N:ℝ)+1)*q) := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  calc
    _ = ∑ s ∈ range (N+1), wt (N+1) q (s+1) := by
      apply sum_congr rfl
      intro s _
      have h : ((N:ℝ)+1)*(N.choose s : ℝ) = ((N+1).choose (s+1) : ℝ)*((s:ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N s
      simp only [wt, Nat.succ_sub_succ_eq_sub, pow_succ]
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (q^s*q*(1-q)^(N-s))*h
    _ ≤ 1 := by
      have hm := mass (N+1) q
      rw [sum_range_succ'] at hm
      linarith [mass_pos (N+1) ⟨hq.le,h1⟩ 0]

private theorem prob {p : ℝ} (hp : p ∈ Set.Icc 0 1) (r : ℕ) :
    1-(1-p)^r ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp.2) _)⟩

private theorem bounds {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k r : ℕ) :
    hit N p k r ∈ Set.Icc 0 1 ∧ hit N p k r ≤ r*p*(N*p)^k := by
  induction k generalizing r with
  | zero =>
    refine ⟨prob hp r, ?_⟩
    simp only [hit,pow_zero,mul_one]
    have h := one_add_mul_le_pow (a := -p) (by linarith [hp.2]) r
    simp only [← sub_eq_add_neg,mul_neg] at h
    linarith
  | succ k ih =>
    let q := 1-(1-p)^r
    have hq := prob hp r
    change (_ ∈ Set.Icc 0 1 ∧ _)
    change (∑ s ∈ range (N+1), wt N q s * hit N p k s) ∈ Set.Icc 0 1 ∧ _
    constructor
    · constructor
      · exact sum_nonneg (fun s _ => mul_nonneg (mass_pos N hq s) (ih s).1.1)
      · calc
          _ ≤ ∑ s ∈ range (N+1), wt N q s := sum_le_sum (fun s _ => mul_le_of_le_one_right (mass_pos N hq s) (ih s).1.2)
          _ = 1 := mass _ _
    · change (∑ s ∈ range (N+1), wt N q s * hit N p k s) ≤ _
      have qr : q ≤ r*p := by
        have h := one_add_mul_le_pow (a := -p) (by linarith [hp.2]) r
        simp only [← sub_eq_add_neg,mul_neg] at h
        dsimp [q]; linarith
      calc
        _ ≤ ∑ s ∈ range (N+1), wt N q s * (s*p*(N*p)^k) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih s).2 (mass_pos N hq s)
        _ = N*q*(p*(N*p)^k) := by rw [← firstMoment N q,sum_mul]; apply sum_congr rfl; intros; ring
        _ ≤ N*(r*p)*(p*(N*p)^k) := by have := hp.1; gcongr
        _ = _ := by ring

private theorem tailBound {p : ℝ} (hp : p ∈ Set.Icc 0 1) (r : ℕ) :
    (1-p)^r ≤ 1/(1+r*p) := by
  have hpos : 0 < 1+(r:ℝ)*p := by have := hp.1; positivity
  apply (le_div_iff₀ hpos).mpr
  calc
    _ ≤ (1-p)^r*(1+p)^r := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith [hp.1]) r) (pow_nonneg (sub_nonneg.mpr hp.2) _)
    _ = ((1-p)*(1+p))^r := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1])) (by nlinarith [sq_nonneg p])

private theorem failure {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hu : 2 ≤ N*p)
    (k r : ℕ) (hr : 0 < r) : 1-hit N p k r ≤ 3*k/(N*p) + (2/(N*p))^k/(p*r) := by
  let u := (N:ℝ)*p
  have up : 0 < u := by dsimp [u]; linarith
  have pp : 0 < p := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N (α := ℝ)) h
    linarith
  have np : 0 < (N:ℝ) := by by_contra! h; have := mul_nonpos_of_nonpos_of_nonneg h pp.le; linarith
  induction k generalizing r with
  | zero =>
    simp only [hit,sub_sub_cancel,Nat.cast_zero,mul_zero,zero_div,zero_add,pow_zero]
    apply (tailBound hp r).trans
    exact one_div_le_one_div_of_le (by positivity) (by linarith [mul_comm (r:ℝ) p])
  | succ k ih =>
    let q := 1-(1-p)^r
    have rp : 0 < (r:ℝ) := by exact_mod_cast hr
    have pq : p ≤ q := by
      dsimp [q]
      linarith [pow_le_of_le_one (sub_nonneg.mpr hp.2) (show 1-p≤1 by linarith) hr.ne']
    have qp := pp.trans_le pq
    have q1 : q ≤ 1 := (prob hp r).2
    have invq : 1/q ≤ 1+1/(p*r) := by
      apply (div_le_iff₀ qp).mpr
      have bnd := (le_div_iff₀ (show 0<1+(r:ℝ)*p by positivity)).mp (tailBound hp r)
      dsimp [q]
      field_simp
      nlinarith
    let t := (2/u)^k
    have t0 : 0 ≤ t := by dsimp [t]; positivity
    have t1 : t ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one up).mpr hu)
    let c := 3*(k:ℝ)/u
    have c0 : 0 ≤ c := by dsimp [c]; positivity
    let K := 2*t/p
    have K0 : 0 ≤ K := by dsimp [K]; positivity
    have point (s : ℕ) : 1-hit N p k s ≤ c + K/(s+1) + (if s=0 then 1 else 0) := by
      cases s with
      | zero =>
        simp only [Nat.cast_zero,zero_add,div_one,if_true]
        linarith [(bounds hp k 0 (N := N)).1.1]
      | succ s =>
        simp only [Nat.succ_ne_zero,if_false,add_zero]
        refine (ih (s+1) (by omega)).trans (add_le_add_right ?_ _)
        change t/(p*(s+1 : ℕ)) ≤ (2*t/p)/((s+1 : ℕ)+1)
        push_cast
        rw [div_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg (mul_nonneg t0 pp.le) (Nat.cast_nonneg s (α := ℝ))]
    have form : 1-hit N p (k+1) r = ∑ s ∈ range (N+1), wt N q s*(1-hit N p k s) := by
      simp only [mul_sub,mul_one,sum_sub_distrib,mass]; rfl
    have sumForm :
        (∑ s ∈ range (N+1), wt N q s*(c+K/(s+1)+(if s=0 then 1 else 0))) =
        c + K*(∑ s ∈ range (N+1), wt N q s/(s+1)) + (1-q)^N := by
      simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul,mul_ite,mul_one,mul_zero]
      congr 1
      · congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intros
        ring
      · simp [wt]
    have zeroMass : (1-q)^N ≤ 1/u := (tailBound ⟨qp.le,q1⟩ N).trans
      (one_div_le_one_div_of_le up (by dsimp [u]; nlinarith [mul_nonneg np.le (sub_nonneg.mpr pq)]))
    have moment := (invMoment N qp q1).trans (one_div_le_one_div_of_le (mul_pos np qp)
      (by nlinarith : (N:ℝ)*q ≤ ((N:ℝ)+1)*q))
    have scale : K * (1/(N*q)) = (2*t/u)*(1/q) := by dsimp [K,u]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    calc
      _ = _ := form
      _ ≤ _ := sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (point s) (mass_pos N ⟨qp.le,q1⟩ s))
      _ = _ := sumForm
      _ ≤ c + K*(1/(N*q)) + 1/u := by gcongr
      _ ≤ c + (2*t/u)*(1+1/(p*r)) + 1/u := by rw [scale]; gcongr
      _ ≤ (3*(k:ℝ)+3)/u + (2/u)^ (k+1)/(p*r) := by
        rw [pow_succ]
        change c + (2*t/u)*(1+1/(p*r)) + 1/u ≤ _ + (t*(2/u))/(p*r)
        dsimp [c]
        have h := div_le_div_of_nonneg_right (show 2*t ≤ 2 by linarith) up.le
        linarith only [show 3*(k:ℝ)/u + (2*t/u)*(1+1/(p*r)) + 1/u -
          ((3*k+3)/u + (t*(2/u))/(p*r)) = 2*t/u-2/u by ring, h]
      _ = _ := by push_cast; dsimp [u]; ring

end Percol313863

open Percol313863 in
theorem OMA.solution : type_of% @OMA.S_mo_313863.main := by
  intro d p hp
  let a (N : ℕ) := p N / ((N:ℝ)^(-((d:ℝ)/(d+1))))
  let u (N : ℕ) := (N:ℝ)*p N
  have rel (N : ℕ) (hN : 1 ≤ N) : p N * (u N)^d = (a N)^(d+1) := by
    have np : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    dsimp only [a,u]
    rw [Real.rpow_neg np,div_inv_eq_mul,mul_pow,mul_pow,← Real.rpow_mul_natCast np]
    have ex : ((d:ℝ)/(d+1)) * ((d+1 : ℕ):ℝ) = d := by push_cast; field_simp
    rw [ex,Real.rpow_natCast,pow_succ]
    ring
  constructor
  · intro h
    change Tendsto a atTop (𝓝 0) at h
    apply squeeze_zero' (g := fun N => (a N)^(d+1)) (Eventually.of_forall (fun N => (bounds (hp N) d 1 (N := N)).1.1))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      simpa [← rel N hN,u] using (bounds (hp N) d 1 (N := N)).2
    · simpa using h.pow (d+1)
  · intro h
    change Tendsto a atTop atTop at h
    have hu : Tendsto u atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ h
      filter_upwards [eventually_ge_atTop 1] with N hN
      dsimp [a,u]
      rw [Real.rpow_neg (Nat.cast_nonneg _),div_inv_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (hp N).1
      calc
        _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
          ((div_le_one (by positivity)).mpr (by linarith))
        _ = _ := Real.rpow_one _
    have ia : Tendsto (fun N => (a N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h
    have iu : Tendsto (fun N => (u N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
    have hf : Tendsto (fun N => 1-hit N (p N) d 1) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun N => sub_nonneg.mpr (bounds (hp N) d 1 (N := N)).1.2))
        (g := fun N => (3*d : ℝ)*(u N)⁻¹ + (2:ℝ)^d*((a N)⁻¹)^(d+1))
      · filter_upwards [hu.eventually_ge_atTop 2,eventually_ge_atTop 1] with N hU hN
        have f := failure (hp N) hU d 1 (by decide)
        simp only [Nat.cast_one,mul_one] at f
        convert f using 1
        rw [inv_pow, ← rel N hN]
        dsimp only [u]
        simp only [div_pow, div_eq_mul_inv,mul_inv_rev]
        ring
      · simpa using (iu.const_mul (3*d:ℝ)).add ((ia.pow (d+1)).const_mul ((2:ℝ)^d))
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hf
