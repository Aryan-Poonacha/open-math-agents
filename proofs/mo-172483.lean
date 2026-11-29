import OMAStatements.S_mo_172483
open Filter Finset OMA.S_mo_172483
open scoped Topology

namespace NormalPair

lemma block_mean (w : ℕ → ℝ) (s L : ℕ) (hL : 0 < L) (v : ℝ)
    (per : Function.Periodic (fun n => w (s+n)) L)
    (block : ∑ n ∈ range L, w (s+n) = L * v) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, w i) / (N : ℝ)) atTop (𝓝 v) := by
  let total (n : ℕ) := ∑ i ∈ range n, w i
  let err (n : ℕ) := total n - (n : ℝ)*v
  have step (n : ℕ) : total (s+n+L) = total (s+n) + (L : ℝ)*v := by
    simp only [total]
    rw [show s+n+L = s+(L+n) by omega, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add, block]
    have hh (i : ℕ) : w (s+(L+i)) = w (s+i) := by
      simpa only [Nat.add_comm L i] using per i
    simp only [hh]
    ring
  have pe : Function.Periodic (fun n => err (s+n)) L := by
    intro n
    dsimp only [err]
    rw [← Nat.add_assoc, step]
    push_cast
    ring
  let M := ∑ i ∈ range L, ‖err (s+i)‖
  have bound : ∀ᶠ N in atTop, ‖err N‖ ≤ M := by
    filter_upwards [eventually_ge_atTop s] with N hN
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hN
    have eq : err (s+(n%L)) = err (s+n) := pe.map_mod_nat n
    rw [← eq]
    exact Finset.single_le_sum (f := fun i => ‖err (s+i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt _ hL))
  have small : Tendsto (fun N : ℕ => err N / (N : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat M)
    filter_upwards [bound] with N hn
    simpa [norm_div] using div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) N)
  apply (show Tendsto (fun N : ℕ => err N / (N : ℝ) + v) atTop (𝓝 v) by
    simpa using small.add_const v).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  dsimp [err,total]
  field_simp
  ring

lemma freq (x : ℚ) (b : ℕ) (d : Fin b) (s L : ℕ) (hL : 0 < L)
    (per : Function.Periodic (fun n => digit x b (s+n)) L)
    (block : (∑ n ∈ range L, if digit x b (s+n) = d.val then (1:ℝ) else 0) =
      L * (1/(b:ℝ))) :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => digit x b n = d.val)).card : ℝ) /
      (N : ℝ)) atTop (𝓝 (1/(b:ℝ))) := by
  simpa only [Finset.sum_boole] using block_mean
    (fun n => if digit x b n = d.val then (1:ℝ) else 0) s L hL (1/(b:ℝ))
    (fun n => congrArg (fun z => if z = d.val then (1:ℝ) else 0) (per n)) block

def q (k : ℕ) := 19 * 3 ^ k
def h (k : ℕ) := 9 * 3 ^ k
def val (k : ℕ) : ℚ := 1/(q k : ℚ)

lemma digit_formula (q b n : ℕ) : digit (1/(q:ℚ)) b n = b^(n+1)/q % b := by
  simp only [digit, mul_one_div, ← Nat.cast_pow, Nat.floor_div_eq_div]

lemma lift_three {a n : ℤ} (hu : 3*n ∣ a+1) : 9*n ∣ a^3+1 := by
  obtain ⟨u,hu⟩ := hu
  refine ⟨u * (3*(n*u)^2 - a), ?_⟩
  rw [show a = 3*n*u-1 by linarith]
  ring

lemma div_half (k : ℕ) : q k ∣ 2^(h k)+1 := by
  have strong (j : ℕ) : (3 * (q j : ℤ)) ∣ 2^(h j)+1 := by
    induction j with
    | zero => norm_num [q,h]
    | succ j ih =>
      have H := lift_three ih
      rw [show h (j+1) = h j * 3 by simp [h,pow_succ,Nat.mul_assoc], pow_mul]
      convert H using 1
      simp [q, pow_succ]
      ring
  have hd : (q k : ℤ) ∣ 2^(h k)+1 := dvd_trans (dvd_mul_left _ _) (strong k)
  exact_mod_cast hd

end NormalPair
namespace NormalPair

lemma complement (k n : ℕ) : digit (val k) 2 n + digit (val k) 2 (n+h k) = 1 := by
  let a := 2^(n+1)
  let b := 2^(n+h k+1)
  obtain ⟨u,hu⟩ := div_half k
  have hsum : a+b = q k * (a*u) := by
    change 2^(n+1)+2^(n+h k+1) = q k*(2^(n+1)*u)
    rw [show n+h k+1 = (n+1)+h k by omega, pow_add]
    calc
      _ = 2^(n+1)*(2^(h k)+1) := by ring
      _ = _ := by rw [hu]; ring
  have hp : 0 < q k := by dsimp [q]; positivity
  have hnz : a % q k ≠ 0 := by
    intro he
    have hd : 19 ∣ a := dvd_trans (show 19 ∣ q k from dvd_mul_right _ _)
      (Nat.dvd_of_mod_eq_zero he)
    have bad : 19 ∣ 2 := (show Nat.Prime 19 by decide).dvd_of_dvd_pow hd
    norm_num at bad
  have hr : q k ≤ a%q k + b%q k := by
    by_contra! small
    have z : (a+b) % q k = 0 := by simp [hsum]
    rw [Nat.add_mod, Nat.mod_eq_of_lt small] at z
    omega
  have sums := Nat.add_div_eq_of_le_mod_add_mod hr hp
  rw [hsum,Nat.mul_div_cancel_left _ hp] at sums
  have even : (a*u)%2 = 0 := by simp [a, pow_succ, Nat.mul_mod]
  simp only [val, digit_formula]
  change a/q k%2 + b/q k%2 = 1
  omega

lemma binary (k : ℕ) : simplyNormal (val k) 2 := by
  intro d
  let w := digit (val k) 2
  have comp (n : ℕ) : w n + w (n+h k) = 1 := complement k n
  have per : Function.Periodic w (h k + h k) := by
    intro n
    rw [← Nat.add_assoc]
    have ha := comp n
    have hb := comp (n+h k)
    omega
  apply freq _ _ d 0 (h k+h k) (by dsimp [h]; positivity) (by simpa using per)
  simp only [Nat.zero_add]
  change (∑ n ∈ range (h k+h k), if w n = d.val then (1:ℝ) else 0) = _
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  have pair (i : ℕ) : (if w i = d.val then (1 : ℝ) else 0) +
      (if w (h k+i) = d.val then 1 else 0) = 1 := by
    rw [Nat.add_comm (h k) i]
    have c := comp i
    have := d.isLt
    split_ifs <;> norm_num <;> omega
  simp [pair]
  ring

def trit (n : ℕ) := 3^(n+1) / 19 % 3
lemma shift (k n : ℕ) : digit (val k) 3 (k+n) = trit n := by
  have en : (k+n+1) = k+(n+1) := by omega
  simp only [val,digit_formula,q,trit,en,pow_add]
  rw [mul_comm 19, Nat.mul_div_mul_left _ _ (by positivity : 0 < 3^k)]

lemma trit_per : Function.Periodic trit 18 := by
  intro n
  have base : 3^19 ≡ 3 [MOD (19*3)] := by norm_num [Nat.ModEq]
  have H := base.mul_left (3^n)
  change 3^(n+18+1) / 19 % 3 = 3^(n+1) / 19 % 3
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  apply congrArg (· / 19)
  rw [show n+18+1 = n+19 by omega, pow_add, pow_succ]
  exact H

lemma ternary (k : ℕ) : simplyNormal (val k) 3 := by
  intro d
  apply freq _ _ d k 18 (by decide)
  · intro n
    simpa only [shift] using trit_per n
  · simp only [shift]
    have count : (∑ n ∈ range 18, if trit n = d.val then (1:ℕ) else 0) = 6 := by
      fin_cases d <;> decide
    have hcount : (∑ n ∈ range 18, if trit n = d.val then (1:ℝ) else 0) = 6 := by
      exact_mod_cast count
    rw [hcount]
    norm_num
end NormalPair

open NormalPair

theorem OMA.solution : type_of% @OMA.S_mo_172483.main := by
  have anti : StrictAnti NormalPair.val := by
    apply strictAnti_nat_of_succ_lt
    intro k
    apply one_div_lt_one_div_of_lt (by dsimp [q]; positivity)
    exact_mod_cast (show q k < q (k+1) by
      unfold q
      rw [pow_succ]
      have := Nat.pow_pos (by decide : 0 < 3) (n := k)
      omega)
  apply (Set.infinite_range_of_injective anti.injective).mono
  rintro _ ⟨k,rfl⟩
  have hq : 1 < q k := by dsimp [q]; have := Nat.pow_pos (by decide : 0 < 3) (n := k); omega
  exact ⟨by dsimp [NormalPair.val,q]; positivity, (div_lt_one (by dsimp [q]; positivity)).mpr
    (by exact_mod_cast hq), 2,3,by decide,by decide,by decide,binary k,ternary k⟩
