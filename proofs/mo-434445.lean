import OMAStatements.S_mo_434445
open Finset Filter Real OMA.S_mo_434445
open scoped Topology

namespace PellLValue

abbrev p : ℕ := 13729

/-- The power in Euler's criterion, computed by repeated squaring in the residue field. -/
def powerResidue (a : ℕ) : ℕ :=
  let t0 := a % p
  let t1 := (t0 * t0 * t0) % p
  let t2 := (t1 * t1) % p
  let t3 := (t2 * t2 * t0) % p
  let t4 := (t3 * t3) % p
  let t5 := (t4 * t4 * t0) % p
  let t6 := (t5 * t5 * t0) % p
  let t7 := (t6 * t6) % p
  let t8 := (t7 * t7 * t0) % p
  let t9 := (t8 * t8) % p
  let t10 := (t9 * t9) % p
  let t11 := (t10 * t10) % p
  let t12 := (t11 * t11) % p
  t12

lemma powerResidue_eq (n : ℕ) : (powerResidue n : ZMod p) = (n : ZMod p) ^ (p/2) := by
  dsimp [powerResidue]
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  ring

lemma powerResidue_lt (n : ℕ) : powerResidue n < p := Nat.mod_lt _ (by decide)

lemma powerResidue_one (n : ℕ) : powerResidue n = 1 ↔ (n : ZMod p) ^ (p/2) = 1 := by
  rw [← powerResidue_eq]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have : Fact (1 < p) := ⟨by decide⟩
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (powerResidue_lt n), ZMod.val_one] using hv

def c (n : ℕ) : ℤ :=
  if n % p = 0 then 0 else if powerResidue n = 1 then 1 else -1

lemma prime_cert : p.Prime := by norm_num [p]

lemma neg_ne_one : (-1 : ZMod 13729) ≠ 1 := by decide

lemma char_eq (n : ℕ) : chi p n = c n := by
  have : Fact p.Prime := ⟨prime_cert⟩
  rw [chi, if_pos (by decide), ← jacobiSym.legendreSym.to_jacobiSym]
  have hpow := legendreSym.eq_pow p (n : ℤ)
  simp only [Int.cast_natCast] at hpow
  by_cases h0 : n % p = 0
  · have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero h0)
    simpa [c,h0] using (legendreSym.eq_zero_iff p _).mpr (by simpa using hz : ((n : ℤ) : ZMod p) = 0)
  · have hz : ((n : ℤ) : ZMod p) ≠ 0 := by
      simpa [ZMod.natCast_eq_zero_iff] using (Nat.dvd_iff_mod_eq_zero.not.mpr h0)
    rcases legendreSym.eq_one_or_neg_one p hz with h|h
    · rw [h] at hpow ⊢
      simp [c,h0,powerResidue_one, ← hpow]
    · rw [h] at hpow ⊢
      have hne : (-1 : ZMod p) ≠ 1 := neg_ne_one
      simp [c,h0,powerResidue_one, ← hpow, hne]

def stats : ℕ → ℕ → ℤ → ℤ × Bool
  | _, 0, v => (v,true)
  | j, m+1, v =>
    let next := v + c (j+1)
    let rest := stats (j+1) m next
    (rest.1, decide (-65 ≤ next ∧ next ≤ 65) && rest.2)

def rounded : ℕ → ℕ → ℤ
  | _, 0 => 0
  | j, m+1 => (1000000*c (j+1)) / (j+1 : ℕ) + rounded (j+1) m

def total (n : ℕ) : ℤ := ∑ j ∈ range n, c (j+1)

lemma total_succ (n : ℕ) : total (n+1) = total n + c (n+1) := sum_range_succ ..

lemma stats_spec (j m : ℕ) (v : ℤ) (h : v = total j) :
    (stats j m v).1 = total (j+m) ∧
    ((stats j m v).2 = true → ∀ i, j < i → i ≤ j+m → -65 ≤ total i ∧ total i ≤ 65) := by
  induction m generalizing j v with
  | zero => simp [stats,h]; omega
  | succ m ih =>
    have hh : v+c (j+1) = total (j+1) := by rw [total_succ,h]
    obtain ⟨h1,h2⟩ := ih (j+1) _ hh
    constructor
    · simpa only [stats,Nat.succ_add,Nat.add_succ] using h1
    · intro hok i hlo hhi
      simp only [stats, Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases hi : i = j+1
      · simpa only [hi, ← hh] using hok.1
      · exact h2 hok.2 i (by omega) (by omega)

lemma c_period : Function.Periodic c p := by
  intro n
  simp only [c, Nat.add_mod_right, powerResidue_one, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma total_period (h : total p = 0) : Function.Periodic total p := by
  intro n
  rw [Nat.add_comm, total, sum_range_add]
  change total p + _ = total n
  rw [h,zero_add]
  apply sum_congr rfl
  intro j _
  simpa only [Nat.add_comm p j, Nat.add_right_comm j p 1] using c_period (j+1)

noncomputable def partialSum (n : ℕ) : ℝ := ∑ j ∈ range n, (c (j+1) : ℝ) / (j+1)

lemma rounded_bound (j m : ℕ) : ((rounded j m : ℤ) : ℝ) ≤
    1000000 * (partialSum (j+m) - partialSum j) := by
  induction m generalizing j with
  | zero => simp [rounded]
  | succ m ih =>
    have h := ih (j+1)
    have hint := Int.ediv_mul_le (1000000 * c (j+1)) (by positivity : ((j+1 : ℕ) : ℤ) ≠ 0)
    have hdiv : (((1000000*c (j+1)) / (j+1 : ℕ) : ℤ) : ℝ) ≤ 1000000*(c (j+1) : ℝ)/(j+1) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast hint
    have hstep : partialSum (j+1) = partialSum j + (c (j+1) : ℝ)/(j+1) := sum_range_succ ..
    rw [rounded, Int.cast_add, show j+(m+1) = (j+1)+m by omega]
    rw [hstep] at h
    rw [mul_div_assoc] at hdiv
    linarith

lemma convergence (hb : ∀ n, -65 ≤ total n ∧ total n ≤ 65) :
    ∃ L : ℝ, Tendsto partialSum atTop (𝓝 L) := by
  let w (n : ℕ) : ℝ := 1 / (n+1)
  have hw : Antitone w := fun a b hab ↦ by dsimp [w]; gcongr
  have h := hw.cauchySeq_series_mul_of_tendsto_zero_of_bounded (z := fun j ↦ (c (j+1) : ℝ))
    tendsto_one_div_add_atTop_nhds_zero_nat (b := 65) (fun n ↦ ?_)
  · apply cauchySeq_tendsto_of_complete
    change CauchySeq (fun n ↦ ∑ j ∈ range n, (c (j+1) : ℝ) / ((j : ℝ)+1))
    simpa only [w,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using h
  · rw [Real.norm_eq_abs, abs_le]
    exact_mod_cast hb n

/-- Summation by parts: debiting the remaining negative prefix budget at step n
gives a lower bound which increases with n. -/
lemma lower_limit {L : ℝ} (hL : Tendsto partialSum atTop (𝓝 L))
    (hb : ∀ n, -65 ≤ total n ∧ total n ≤ 65) (N : ℕ) :
    partialSum N - (total N + 65 : ℝ)/(N+1) ≤ L := by
  let low (n : ℕ) := partialSum n - (total n + 65 : ℝ)/(n+1)
  have hg : Monotone low := monotone_nat_of_le_succ fun n ↦ by
    change partialSum n - _ ≤ partialSum (n+1) - _
    rw [show partialSum (n+1) = partialSum n + (c (n+1) : ℝ)/(n+1) from sum_range_succ ..]
    have hp : 0 ≤ (total (n+1) : ℝ) + 65 := by
      exact_mod_cast (by linarith [(hb (n+1)).1] : 0 ≤ total (n+1) + 65)
    have hdiv : ((total (n+1) : ℝ)+65)/((n : ℝ)+1+1) ≤ ((total (n+1) : ℝ)+65)/((n : ℝ)+1) := by
      gcongr; linarith
    simp only [total_succ, Int.cast_add, Nat.cast_add, Nat.cast_one] at hdiv ⊢
    rw [add_div,add_div] at hdiv
    ring_nf at hdiv ⊢
    linarith
  have hh : ∀ n, low n ≤ partialSum n := fun n ↦ sub_le_self _ (div_nonneg (by
    have hp : (-65 : ℝ) ≤ total n := by exact_mod_cast (hb n).1
    linarith) (by positivity))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hL
    ((eventually_ge_atTop N).mono fun n hn ↦ (hg hn).trans (hh n))

set_option maxRecDepth 90000 in
set_option maxHeartbeats 50000000 in
lemma period_stats : stats 0 13729 0 = (0,true) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma initial_sum_certificate : rounded 0 3072 = 4119901 := by decide +kernel

lemma all_bounds : ∀ n, -65 ≤ total n ∧ total n ≤ 65 := by
  have spec := stats_spec 0 p 0 (by simp [total])
  rw [period_stats] at spec
  have period := total_period (by simpa only [Nat.zero_add] using spec.1.symm)
  intro n
  rw [← period.map_mod_nat n]
  rcases Nat.eq_zero_or_pos (n%p) with h|h
  · simp [h,total]
  · exact spec.2 rfl _ h ((Nat.mod_lt _ (by decide : 0 < p)).le.trans (Nat.le_add_left _ _))

lemma threshold_bound : exp eulerMascheroniConstant * log (log (p : ℝ)) < 4.07 := by
  have hUpper := eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hHar : (harmonic 64 : ℝ) < 4.744 := by
    norm_num [harmonic_succ]
  have hlog64 : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  simp only [eulerMascheroniSeq', OfNat.ofNat_ne_zero, if_false] at hUpper
  change eulerMascheroniConstant < (harmonic 64 : ℝ) - log (64 : ℝ) at hUpper
  rw [hlog64] at hUpper
  have hg : eulerMascheroniConstant < 0.586 := by linarith [Real.log_two_gt_d9]
  have he : exp 0.586 < 1.8 := by
    apply lt_of_le_of_lt (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by decide))
    norm_num [sum_range_succ, Nat.factorial_succ]
  have hlog1 : log (p : ℝ) < 9.55 := by
    apply (log_lt_iff_lt_exp (by norm_num [p])).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
    norm_num [sum_range_succ, Nat.factorial_succ, p]
  have hlog2 : log (log (p : ℝ)) < 2.26 := by
    apply (log_lt_iff_lt_exp (Real.log_pos (by norm_num [p]))).mpr
    apply hlog1.trans
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ, Nat.factorial_succ]
  have hg' := (Real.exp_lt_exp.mpr hg).trans he
  calc
    _ ≤ exp eulerMascheroniConstant * 2.26 := by gcongr
    _ ≤ 1.8 * 2.26 := by gcongr
    _ < 4.07 := by norm_num

end PellLValue

open PellLValue in
theorem OMA.solution : type_of% @OMA.S_mo_434445.main := by
  refine ⟨p, by decide, Or.inl ⟨prime_cert.prime.squarefree, by decide⟩, ?_, ?_⟩
  · refine ⟨206729869869862297878141408766377863702405236056903428666645801467948670934295784076352743184070055549780,
      1764346087588832750884006459073648022514555926659127710310338859327880097286527931924281496170920222937, ?_⟩
    norm_num [p]
  · obtain ⟨L,hL⟩ := convergence all_bounds
    refine ⟨L, ?_, threshold_bound.trans ?_⟩
    · simp only [char_eq]
      exact hL
    have hround := rounded_bound 0 3072
    rw [initial_sum_certificate] at hround
    norm_num [show partialSum 0 = 0 by simp [partialSum]] at hround
    have hlow := lower_limit hL all_bounds 3072
    have hb : (total 3072 : ℝ) ≤ 65 := by exact_mod_cast (all_bounds 3072).2
    norm_num at hlow
    linarith
