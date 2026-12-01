import OMAStatements.S_mo_392036

namespace OMA.MO392036

open OMA.S_mo_392036 Finset

private theorem shift_sum (f : ℕ → ℝ) (n : ℕ) (hf : ∀ k, f (k+n) = f k) (a : ℕ) :
    (∑ k ∈ range n, f (a+k)) = ∑ k ∈ range n, f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := (sum_range_succ' (fun k => f (a+k)) n).symm.trans (sum_range_succ (fun k => f (a+k)) n)
    change (∑ k ∈ range n, f (a+(k+1))) + f (a+0) = (∑ k ∈ range n, f (a+k)) + f (a+n) at h
    rw [Nat.add_zero, hf a, ih] at h
    simpa only [Nat.succ_add, Nat.add_succ] using add_right_cancel h

private theorem interleave (f : ℕ → ℝ) (n : ℕ) :
    (∑ l ∈ range n, (f (2*l)+f (2*l+1))) = ∑ t ∈ range (2*n), f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_succ, sum_range_succ, sum_range_succ, ih]; ring

/- The common half-step in the two angles contributes the two parities.
After a cyclic shift the indices 2l and 2l+1 fill two complete periods. -/
private theorem twice_sum (F : ℤ → ℤ → ℝ) (n : ℕ)
    (h₁ : ∀ a b, F (a+n) b = F a b) (h₂ : ∀ a b, F a (b+n) = F a b) :
    (∑ k ∈ range n, ∑ l ∈ range n,
      (F ((k:ℤ)-l) (k+l) + F ((k:ℤ)-l) (k+l+1))) =
      2 * ∑ i ∈ range n, ∑ j ∈ range n, F i j := by
  let g (l k : ℕ) := F ((k:ℤ)-l) (k+l) + F ((k:ℤ)-l) (k+l+1)
  have hg (l k : ℕ) : g l (k+n) = g l k := by
    dsimp [g]
    rw [show (k:ℤ)+n-l = (k-l)+n by ring, show (k:ℤ)+n+l = (k+l)+n by ring,
      show (k:ℤ)+l+n+1 = (k+l+1)+n by ring, h₁, h₁, h₂, h₂]
  change (∑ k ∈ range n, ∑ l ∈ range n, g l k) = _
  rw [sum_comm]
  calc
    _ = ∑ l ∈ range n, ∑ k ∈ range n, (F k (k+2*l) + F k (k+2*l+1)) := by
      apply sum_congr rfl
      intro l _
      rw [← shift_sum (g l) n (hg l) l]
      apply sum_congr rfl
      intro k _
      dsimp [g]
      ring_nf
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro k _
      let f := fun j : ℕ => F k ((k:ℤ)+j)
      have hcut : (∑ l ∈ range n, (F k (k+2*l)+F k (k+2*l+1))) =
          ∑ t ∈ range (2*n), f t := by
        convert interleave f n using 2
        dsimp [f]
        ring_nf
      rw [hcut, two_mul n, sum_range_add]
      have hh (l : ℕ) : f (n+l) = f l := by dsimp [f]; rw [show (k:ℤ)+(n+l) = (k+l)+n by ring, h₂]
      simp only [hh]
      have hshift := shift_sum (fun j : ℕ => F k j) n (by intro j; simpa using h₂ k j) k
      change (∑ t ∈ range n, F k ((k:ℤ)+t)) + _ = _
      simpa [f, two_mul, Nat.cast_add] using congrArg (fun t : ℝ => t+t) hshift

/- Each exponential-series coefficient is a nonnegative multiple of a square. -/
private theorem exp_kernel (S : Finset ℕ) (h a : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, h i * h j * Real.exp (R*a i*a j) := by
  have hs (i j : ℕ) : HasSum (fun m : ℕ => (h i*h j)*((R*a i*a j)^m / m.factorial))
      (h i*h j*Real.exp (R*a i*a j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (R*a i*a j)).mul_left (h i*h j)
  apply hasSum_le _ hasSum_zero
    (hasSum_sum (s := S) fun i _ => hasSum_sum (s := S) fun j _ => hs i j)
  intro m
  change 0 ≤ ∑ i ∈ S, ∑ j ∈ S, _
  have he : (∑ i ∈ S, ∑ j ∈ S, h i*h j*((R*a i*a j)^m / m.factorial)) =
      (R^m / m.factorial)*(∑ i ∈ S, h i * (a i)^m)^2 := by
    simp only [sq, mul_pow, sum_mul, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [he]
  positivity

private noncomputable def term (r θ φ x y : ℝ) : ℝ :=
  (Real.cos x - Real.cos (y-φ)) * Real.exp (r*(Real.cos x + Real.cos (y+θ)))

private theorem transformed (r θ φ u v : ℝ) :
    term r θ φ (u-v) (u+v) = 2 *
      (Real.sin (u-φ/2)*Real.sin (v-φ/2) *
        Real.exp (2*r*Real.cos (u+θ/2)*Real.cos (v+θ/2))) := by
  unfold term
  rw [Real.cos_sub_cos, Real.cos_add_cos]
  rw [show (u-v+(u+v-φ))/2 = u-φ/2 by ring,
      show ((u-v)-(u+v-φ))/2 = -(v-φ/2) by ring,
      show ((u-v)+(u+v+θ))/2 = u+θ/2 by ring,
      show ((u-v)-(u+v+θ))/2 = -(v+θ/2) by ring,
      Real.sin_neg, Real.cos_neg]
  ring_nf

private theorem positive_sum (n : ℕ) (hn : 0 < n) (r θ φ : ℝ) (hr : 0 ≤ r) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, term r θ φ (angle n i) (angle n j) := by
  let F (a b : ℤ) := term r θ φ (angle n a) (angle n b)
  have hp (a : ℤ) : angle n (a+n) = angle n a+2*Real.pi := by
    simp only [angle,Int.cast_add,Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hh := twice_sum F n (by
    intro a b; simp [F,term,hp,Real.cos_add_two_pi]) (by
    intro a b
    dsimp [F,term]
    rw [hp,show angle n b+2*Real.pi-φ = (angle n b-φ)+2*Real.pi by ring,
      show angle n b+2*Real.pi+θ = (angle n b+θ)+2*Real.pi by ring,
      Real.cos_add_two_pi,Real.cos_add_two_pi])
  let U (e : ℤ) (k : ℕ) := angle n k + (2*Real.pi/n)*(e:ℝ)/2
  have hv (e : ℤ) (k l : ℕ) : F ((k:ℤ)-l) (k+l+e) =
      term r θ φ (U e k-U e l) (U e k+U e l) := by
    dsimp [F,U,angle]
    push_cast
    congr 1 <;> ring
  have pos (e : ℤ) : 0 ≤ ∑ k ∈ range n, ∑ l ∈ range n, F ((k:ℤ)-l) (k+l+e) := by
    simp_rw [hv,transformed]
    simp_rw [← mul_sum]
    apply mul_nonneg (by norm_num)
    exact exp_kernel _ (fun k => Real.sin (U e k-φ/2)) (fun k => Real.cos (U e k+θ/2))
      (show 0 ≤ 2*r by positivity)
  have h0 := pos 0
  simp only [add_zero] at h0
  have h1 := pos 1
  simp only [sum_add_distrib] at hh
  change 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, F i j
  linarith

private noncomputable def proj (n : ℕ) (r θ φ : ℝ) : ℝ :=
  ∑ j ∈ range n, Real.cos (angle n j-φ) * weight n r θ j

private theorem cross (n : ℕ) (hn : 0 < n) (r θ φ : ℝ) (hr : 0 ≤ r) :
    proj n r θ φ * denom n r 0 ≤ proj n r 0 0 * denom n r θ := by
  have he : (∑ i ∈ range n, ∑ j ∈ range n, term r θ φ (angle n i) (angle n j)) =
      proj n r 0 0 * denom n r θ - denom n r 0 * proj n r θ φ := by
    rw [sum_comm]
    simp only [proj,denom,sum_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp [term,weight,mul_add,Real.exp_add]
    ring
  linarith [positive_sum n hn r θ φ hr]

private theorem projection (n : ℕ) (r θ φ : ℝ) :
    proj n r θ φ = (Complex.exp (-((φ : ℂ)*Complex.I))*num n r θ).re := by
  rw [proj,num,mul_sum,Complex.re_sum]
  apply sum_congr rfl; intro j _
  rw [← mul_assoc, ← Complex.exp_add,
    show -((φ : ℂ)*Complex.I)+(angle n j : ℂ)*Complex.I = ((angle n j-φ : ℝ):ℂ)*Complex.I by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re]

end OMA.MO392036

open OMA.MO392036 OMA.S_mo_392036 in
theorem OMA.solution : type_of% @OMA.S_mo_392036.main := by
  intro n hn r hr θ _
  let z := num n r θ
  have h := cross n hn r θ z.arg hr
  rw [projection,projection] at h
  have hz : Complex.exp (-((z.arg:ℂ)*Complex.I))*z = (‖z‖ : ℂ) := by
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  change (Complex.exp (-((z.arg:ℂ)*Complex.I))*z).re * _ ≤ _ at h
  simp only [hz,Complex.ofReal_re,Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul] at h
  have hd (t : ℝ) : 0 < denom n r t := Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨0,Finset.mem_range.mpr hn⟩
  apply (div_le_div_iff₀ (hd θ) (hd 0)).mpr
  exact h.trans (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (hd θ).le)
