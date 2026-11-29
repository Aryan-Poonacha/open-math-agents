import OMAStatements.S_mo_140095

open OMA.S_mo_140095 Filter Finset
open scoped Topology
namespace CircleAverage

lemma modulus (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_shift (x : ℝ) (n : ℤ) : phase (x-n) = phase x := by
  unfold phase
  rw [show ((2*Real.pi*(x-n):ℝ):ℂ)*Complex.I =
    ((2*Real.pi*x:ℝ):ℂ)*Complex.I - (n:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

lemma chord (x : ℝ) : 4*nearInt x ≤ ‖phase x - 1‖ := by
  let d := x - (round x : ℝ)
  have h : |d| ≤ 1/2 := abs_sub_round x
  have hc : |Real.pi*d| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hc
  rw [abs_mul,abs_of_pos Real.pi_pos] at hs
  rw [show 2/Real.pi*(Real.pi*|d|) = 2*|d| by field_simp] at hs
  rw [← phase_shift x (round x)]
  change 4*|d| ≤ ‖Complex.exp (((2*Real.pi*d:ℝ):ℂ)*Complex.I)-1‖
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show 2*Real.pi*d/2 = Real.pi*d by ring]
  norm_num
  linarith

noncomputable def avg (R : ℕ) (x : ℝ) := (R : ℂ)⁻¹ * ∑ r ∈ Icc 1 R, phase ((r:ℝ)*x)

lemma norm_avg (R : ℕ) (hr : 0 < R) (x : ℝ) :
    ‖avg R x‖ ≤ (3/2) / ((R : ℝ)*nearInt x+1) := by
  let S := ∑ r ∈ Icc 1 R, phase ((r:ℝ)*x)
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  have hd : 0 ≤ nearInt x := abs_nonneg _
  have h1 : ‖S‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    simp [modulus,Nat.card_Icc]
  have hgeom : S*(phase x-1) = (phase x)^(R+1) - phase x := by
    have hpow (n : ℕ) : phase ((n:ℝ)*x) = phase x ^ n := by
      unfold phase
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hI : (Icc 1 R : Finset ℕ) = Ico 1 (R+1) := by ext r; simp
    simpa [S,hI,hpow] using geom_sum_Ico_mul (phase x) (m := 1) (n := R+1) (by omega)
  have h2 : ‖S‖*‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul,hgeom]
    simpa [norm_pow,modulus,show (1:ℝ)+1=2 by norm_num] using norm_sub_le ((phase x)^(R+1)) (phase x)
  have h3 := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg S)
  have he : ‖avg R x‖ = ‖S‖/(R:ℝ) := by
    simp [avg,S,norm_mul,Complex.norm_natCast,div_eq_inv_mul]
  rw [he,div_le_div_iff₀ hR (by positivity)]
  nlinarith

lemma mem_modes' (n : ℕ) (k : ℤ) : k ∈ modes n ↔ k ≠ 0 ∧ k.natAbs ≤ n := by
  simp only [modes,mem_erase,mem_Icc]
  omega

lemma low {N : ℕ} {K : ℝ} (hK : 0 ≤ K) (hN : ⌊K⌋₊ ≤ N) :
    (modes N).filter (fun (k : ℤ) ↦ ¬ K < |(k:ℝ)|) = modes ⌊K⌋₊ := by
  ext k
  simp only [mem_filter,mem_modes',not_lt]
  have he : |(k:ℝ)| ≤ K ↔ k.natAbs ≤ ⌊K⌋₊ := by rw [Nat.le_floor_iff hK,Nat.cast_natAbs,Int.cast_abs]
  rw [he]
  omega

end CircleAverage
open CircleAverage

theorem OMA.solution : type_of% @OMA.S_mo_140095.main := by
  rintro φ ⟨B,hB,hφ⟩
  refine ⟨B*(3/2),by positivity,?_⟩
  intro R K ω θ hR hK s t hs ht
  let f := modeTerm φ R ω θ
  let L := ∑ k ∈ modes ⌊K⌋₊, f k
  have hsplit : (fun N ↦ (∑ k ∈ (modes N).filter (fun (j : ℤ) ↦ K < |(j:ℝ)|),f k) + L)
      =ᶠ[atTop] (fun N ↦ ∑ k ∈ modes N, f k) := by
    filter_upwards [eventually_ge_atTop ⌊K⌋₊] with N hN
    dsimp only [L]
    rw [← low (le_trans (Nat.cast_nonneg R) hK.le) hN]
    exact sum_filter_add_sum_filter_not _ _ _
  have heq : t+L=s := tendsto_nhds_unique ((ht.add_const L).congr' hsplit) hs
  have heach (k : ℤ) (hk : k ∈ modes ⌊K⌋₊) :
      ‖f k‖ ≤ (B*(3/2))*((1 / |(k:ℝ)|)*(1/((R:ℝ)*nearInt ((k:ℝ)*ω)+1))) := by
    have hnorm := norm_avg R hR ((k:ℝ)*ω)
    have hterm : f k = φ k * avg R ((k:ℝ)*ω) * phase ((k:ℝ)*θ) := by simp only [f,modeTerm,avg,mul_assoc]
    rw [hterm,norm_mul,modulus,mul_one,norm_mul]
    have hb := hφ k ((mem_modes' _ _).mp hk).1
    exact (mul_le_mul hb hnorm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← heq]
  apply (norm_add_le _ _).trans
  rw [add_comm _ ‖t‖]
  apply add_le_add_right
  dsimp only [L]
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum heach)
