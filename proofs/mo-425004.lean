import OMAStatements.S_mo_425004

namespace ZetaTailCF

open OMA.S_mo_425004 Filter
open scoped Topology

noncomputable section

def poly (k x : ℝ) := x ^ 3 + (x-1)^3 + 2*k*(k-1)*(2*x-1)

def step (k n : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let d := w.2 + 2*k*(k-1)*(2*n+1)*w.1
  (w.1 + d/(n+1)^3, d)

def col (k : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, w => w
  | n+1, w => step k n (col k n w)

def pcol (k : ℝ) (n : ℕ) := col k n (1,0)
def qcol (k : ℝ) (n : ℕ) := col k n (0,1)

def shift (k n : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((k^3+2*k*n^2+2*k^2*n)*w.1+w.2,
    4*k^2*n^4*w.1+(k^3+2*k*n^2-2*k^2*n)*w.2)

theorem intertwine (k n : ℝ) (hn : n+1 ≠ 0) (w : ℝ × ℝ) :
    step (k+1) n (shift k n w) = shift k (n+1) (step k n w) := by
  apply Prod.ext <;> dsimp [step, shift] <;> field_simp [hn] <;> ring

theorem shift_col (k : ℝ) (n : ℕ) (w : ℝ × ℝ) :
    col (k+1) n (shift k 0 w) = shift k n (col k n w) := by
  induction n with
  | zero => simp [col]
  | succ n ih =>
    rw [col, col, ih, Nat.cast_succ, intertwine _ _ (by positivity)]

theorem linear_col (k : ℝ) (n : ℕ) (a b : ℝ) :
    col k n (a,b) =
      (a*(pcol k n).1 + b*(qcol k n).1, a*(pcol k n).2+b*(qcol k n).2) := by
  induction n with
  | zero => simp [col, pcol, qcol]
  | succ n ih =>
    change step k n (col k n (a,b)) = _
    rw [ih]
    change _ = (a*(step k n (pcol k n)).1+b*(step k n (qcol k n)).1,
      a*(step k n (pcol k n)).2+b*(step k n (qcol k n)).2)
    apply Prod.ext <;> dsimp [step] <;> ring

theorem determinant (k : ℝ) (n : ℕ) :
    (pcol k n).1*(qcol k n).2 - (qcol k n).1*(pcol k n).2 = 1 := by
  induction n with
  | zero => norm_num [pcol, qcol, col]
  | succ n ih =>
    change (step k n (pcol k n)).1*(step k n (qcol k n)).2 -
      (step k n (qcol k n)).1*(step k n (pcol k n)).2 = 1
    rw [← ih]
    dsimp [step]
    ring

theorem lower_col {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    1 ≤ (pcol k n).1 ∧ 0 ≤ (pcol k n).2 := by
  induction n with
  | zero => norm_num [pcol,col]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih
    have h0 : 0 ≤ (pcol k n).1 := by linarith
    have hc : 0 ≤ 2*k*(k-1)*(2*(n:ℝ)+1) := by
      have : 0 ≤ k-1 := by linarith
      positivity
    have hd := add_nonneg h2 (mul_nonneg hc h0)
    exact ⟨le_add_of_le_of_nonneg h1 (div_nonneg hd (by positivity)), hd⟩

theorem equations (k : ℝ) (n : ℕ) :
    let u := pcol k n
    let v := qcol k n
    let U := pcol (k+1) n
    let V := qcol (k+1) n
    let t := k^3 + 2*k*(n:ℝ)^2 + 2*k^2*n
    k^3*U.1 = t*u.1+u.2 ∧ U.1+k^3*V.1 = t*v.1+v.2 := by
  have h := congrArg Prod.fst (shift_col k n (1,0))
  have j := congrArg Prod.fst (shift_col k n (0,1))
  have h0 : shift k 0 (1,0) = (k^3,0) := by simp [shift]
  have j0 : shift k 0 (0,1) = (1,k^3) := by simp [shift]
  rw [h0, linear_col] at h
  rw [j0, linear_col] at j
  exact ⟨by simpa [shift, pcol] using h, by simpa [shift, qcol] using j⟩

theorem shift_ratio (k : ℝ) (hk : 1 ≤ k) (n : ℕ) :
    (qcol (k+1) n).1 / (pcol (k+1) n).1 =
      (qcol k n).1 / (pcol k n).1 - (k^3)⁻¹ +
        1 / (k^3*(pcol k n).1*(pcol (k+1) n).1) := by
  obtain ⟨a,b⟩ := equations k n
  have h1 := (lower_col hk n).1
  have h2 := (lower_col (k := k+1) (by linarith) n).1
  have hd := determinant k n
  have hk0 : k ≠ 0 := by linarith
  have hu : (pcol k n).1 ≠ 0 := by linarith
  have hv : (pcol (k+1) n).1 ≠ 0 := by linarith
  field_simp [hk0, hu, hv]
  linear_combination (pcol k n).1 * b - (qcol k n).1 * a + hd

theorem error_le (k : ℝ) (hk : 1 ≤ k) (n : ℕ) :
    1 / (k^3*(pcol k n).1*(pcol (k+1) n).1) ≤ 1 / ((n:ℝ)+1) := by
  apply one_div_le_one_div_of_le (by positivity)
  have h := (equations k n).1
  have ⟨hp,hd⟩ := lower_col hk n
  have hr : 1 ≤ k^3 := one_le_pow₀ hk
  have hs : 1 ≤ k^2 := one_le_pow₀ hk
  let t := k^3 + 2*k*(n:ℝ)^2+2*k^2*n
  have ht : (n:ℝ)+1 ≤ t := by
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sq_nonneg (n:ℝ)),
      mul_nonneg (show 0 ≤ k^2-1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]
  have ht0 : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  change k^3*(pcol (k+1) n).1 = t * (pcol k n).1 + (pcol k n).2 at h
  calc
    _ ≤ t := ht
    _ ≤ t*(pcol k n).1 := le_mul_of_one_le_right ht0 hp
    _ ≤ k^3*(pcol (k+1) n).1 := by linarith
    _ ≤ _ := by
      have hV := (lower_col (k := k+1) (by linarith) n).1
      calc
        _ ≤ (k^3*(pcol (k+1) n).1)*(pcol k n).1 :=
          le_mul_of_one_le_right (by positivity) hp
        _ = _ := by ring

theorem scaled_step (k n f : ℝ) (hn : 0 ≤ n) (w : ℝ × ℝ) :
    ((n+2)*((n+1)*f))^3 * (step k (n+1) (step k n w)).1 =
    poly k (n+2) * (((n+1)*f)^3 * (step k n w).1) - (n+1)^6 * (f^3*w.1) := by
  dsimp [step,poly]
  have h : n+1+1 ≠ 0 := by linarith
  have h' : n+1 ≠ 0 := by linarith
  field_simp [h,h']
  ring

theorem parts_scaled (k : ℝ) : ∀ n : ℕ,
    parts (poly k) n = ((n.factorial:ℝ)^3*(pcol k n).1, (n.factorial:ℝ)^3*(qcol k n).1)
  | 0 => by norm_num [parts,pcol,qcol,col]
  | 1 => by norm_num [parts,pcol,qcol,col,step,poly]
  | n+2 => by
    rw [parts, parts_scaled k (n+1), parts_scaled k n]
    have aux (w : ℝ × ℝ) :
        poly k ((n:ℝ)+2) * (((n+1).factorial:ℝ)^3*(col k (n+1) w).1) -
          ((n:ℝ)+1)^6*((n.factorial:ℝ)^3*(col k n w).1) =
          (((n+2).factorial:ℝ)^3*(col k (n+2) w).1) := by
      simpa only [col, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add,
        Nat.cast_ofNat, show (n:ℝ)+1+1 = n+2 by ring] using
        (scaled_step k n n.factorial (Nat.cast_nonneg n) (col k n w)).symm
    exact Prod.ext (aux (1,0)) (aux (0,1))

def term (k n : ℕ) : ℝ := (((k:ℝ)+(n:ℝ))^3)⁻¹
def tail (k : ℕ) := ∑' n : ℕ, term k n

theorem summable_term (k : ℕ) : Summable (term k) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^3)⁻¹) k).2
    (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 3))
  unfold term
  simpa [add_comm] using h

theorem tail_pos (k : ℕ) (hk : 1 ≤ k) : 0 < tail k := by
  refine (summable_term k).tsum_pos (fun n => ?_) 0 ?_
  · dsimp [term]; positivity
  · have h : (0:ℝ) < k := by exact_mod_cast hk
    dsimp [term]; positivity

theorem tail_next (k : ℕ) : tail (k+1) = tail k - ((k:ℝ)^3)⁻¹ := by
  have h := (summable_term k).tsum_eq_zero_add
  have hs (n : ℕ) : term k (n+1) = term (k+1) n := by simp [term]; ring_nf
  simp_rw [hs] at h
  change tail k = term k 0 + tail (k+1) at h
  simpa [term, add_comm] using (eq_sub_of_add_eq (by simpa [add_comm] using h.symm) :
    tail (k+1) = tail k - term k 0)

theorem base_cols (n : ℕ) :
    pcol 1 n = (1,0) ∧ qcol 1 n = (∑ j ∈ Finset.range n, term 1 j,1) := by
  induction n with
  | zero => simp [pcol, qcol, col]
  | succ n ih =>
    change step 1 n (pcol 1 n) = _ ∧ step 1 n (qcol 1 n) = _
    rw [ih.1, ih.2, Finset.sum_range_succ]
    simp [step,term,add_comm,one_div]

theorem ratio_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => (qcol k n).1 / (pcol k n).1) atTop (𝓝 (tail k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    convert (summable_term 1).hasSum.tendsto_sum_nat using 1
    · funext n
      simp [(base_cols n).1,(base_cols n).2]
    · rfl
  | succ k hk ih =>
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have he : Tendsto (fun n : ℕ => 1 / ((k:ℝ)^3*(pcol k n).1*(pcol ((k:ℝ)+1) n).1))
        atTop (𝓝 0) := by
      apply squeeze_zero _ (error_le k hk') tendsto_one_div_add_atTop_nhds_zero_nat
      intro n
      have h1 := (lower_col hk' n).1
      have h2 := (lower_col (k := (k:ℝ)+1) (by linarith) n).1
      positivity
    have h := (ih.sub (tendsto_const_nhds (x := ((k:ℝ)^3)⁻¹))).add he
    simpa only [Nat.cast_succ, shift_ratio _ hk', tail_next, add_zero] using h

theorem converge (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => (parts (poly k) n).1 / (parts (poly k) n).2) atTop (𝓝 (tail k)⁻¹) := by
  convert (ratio_tendsto k hk).inv₀ (tail_pos k hk).ne' using 1
  funext n
  rw [parts_scaled]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simpa only [Prod.fst, Prod.snd, inv_div] using
    mul_div_mul_left (pcol k n).1 (qcol k n).1 (pow_ne_zero 3 hf)

theorem split_tail (k : ℕ) (hk : 1 ≤ k) :
    tail k = tail 1 - ∑ j ∈ Finset.range (k-1), term 1 j := by
  have h := (summable_term 1).sum_add_tsum_nat_add (k-1)
  have eqt (j : ℕ) : term 1 (j+(k-1)) = term k j := by
    simp [term, Nat.cast_sub hk]; ring_nf
  simp_rw [eqt] at h
  change _ + tail k = tail 1 at h
  linarith

end
end ZetaTailCF

open Filter OMA.S_mo_425004 ZetaTailCF in
theorem OMA.solution : type_of% @OMA.S_mo_425004.main := by
  intro k hk
  have h : 1 ≤ k := by omega
  have hs := split_tail k h
  have heq : (fun x : ℝ => (2*x-1)*(x*(x-1)+(k:ℝ)^2+((k:ℝ)-1)^2)) = poly k := by
    funext x
    dsimp [poly]
    ring
  refine ⟨?_, converge k h, ?_⟩
  · exact congrArg Inv.inv (by simpa [tail,term,add_comm] using hs)
  · rw [heq]
    exact converge k h
