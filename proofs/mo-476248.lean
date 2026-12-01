import OMAStatements.S_mo_476248

namespace FractionalExample
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

/- A geometric frequency sequence gives both the Hölder estimates and a uniform lower bound for second differences. -/
def freq (n : ℕ) : ℝ := 16 ^ n
def scale (n : ℕ) : ℝ := 4 ^ n
theorem freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity
theorem sc_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem sc_sq (n : ℕ) : scale n ^ 2 = freq n := by
  rw [scale,freq,← pow_mul, Nat.mul_comm, pow_mul]; norm_num
theorem sc_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num)
theorem freq_one (n : ℕ) : 1 ≤ freq n := one_le_pow₀ (by norm_num)
theorem sc_add (m n : ℕ) : scale (m+n) = scale m * scale n := pow_add _ _ _

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,mul_add,Complex.exp_add]
theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
theorem wave_zero : wave 0 = 1 := by simp [wave]
theorem wave_cancel (x : ℝ) : wave x * wave (-x) = 1 := by rw [← wave_add]; simp [wave_zero]
theorem wave_delta (x : ℝ) : ‖wave x - 1‖ ≤ |x| := Real.norm_exp_I_mul_ofReal_sub_one_le
theorem wave_lip (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  calc
    ‖wave x - wave y‖ = ‖wave y * (wave (x-y)-1)‖ := by
      congr 1; rw [mul_sub,← wave_add,mul_one]; ring_nf
    _ ≤ |x-y| := by rw [norm_mul,wave_norm,one_mul]; exact wave_delta _
theorem wave_pi : wave π = -1 := by simpa [wave,mul_comm] using Complex.exp_pi_mul_I
theorem wave_nat (k : ℕ) (x : ℝ) : wave ((k : ℝ)*x) = wave x ^ k := by
  induction k with
  | zero => simp [wave_zero]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

def series (c : ℕ → ℂ) (x : ℝ) : ℂ := ∑' k, c k * wave (freq k * x)

theorem series_summable {c : ℕ → ℂ} (hc : Summable (fun k => ‖c k‖)) (x : ℝ) :
    Summable (fun k => c k * wave (freq k * x)) :=
  hc.of_norm_bounded (fun k => by rw [norm_mul,wave_norm,mul_one])

theorem series_bound {c : ℕ → ℂ} (hc : Summable (fun k => ‖c k‖)) (x : ℝ) :
    ‖series c x‖ ≤ ∑' k, ‖c k‖ := by
  have h := norm_tsum_le_tsum_norm (series_summable hc x).norm
  simpa only [series,norm_mul,wave_norm,mul_one] using h

theorem scale_geom : Summable (fun k => (scale k)⁻¹) := by
  simpa only [scale,inv_pow] using (summable_geometric_of_lt_one (r := (4:ℝ)⁻¹) (by norm_num) (by norm_num))

theorem freq_geom : Summable (fun k => (freq k)⁻¹) := by
  simpa only [freq,inv_pow] using (summable_geometric_of_lt_one (r := (16:ℝ)⁻¹) (by norm_num) (by norm_num))

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Real Filter Set
open scoped Topology

def invfreq (n : ℕ) : ℂ := (freq n : ℂ)⁻¹
theorem invfreq_norm (n : ℕ) : ‖invfreq n‖ = (freq n)⁻¹ := by
  rw [invfreq,norm_inv,Complex.norm_of_nonneg (freq_pos n).le]
theorem summ_invfreq : Summable (fun k => ‖invfreq k‖) := by simpa only [invfreq_norm] using freq_geom
def rough (x : ℝ) : ℂ := series invfreq x
def delta (f : ℝ → ℂ) (x h : ℝ) : ℂ := (f (x+h) - f x) + (f (x+(-h))-f x)
def waveTerm (n : ℕ) (x : ℝ) : ℂ := invfreq n * wave (freq n*x)
def step (n : ℕ) : ℝ := π / freq n
theorem step_pos (n : ℕ) : 0 < step n := div_pos pi_pos (freq_pos _)

theorem delta_factor (n : ℕ) (x h : ℝ) :
    delta (waveTerm n) x h = waveTerm n x * ((wave (freq n*h)-1)*(1-wave (-(freq n*h)))) := by
  simp only [delta,waveTerm,mul_add,mul_neg,wave_add]
  linear_combination invfreq n * wave (freq n*x) * (wave_cancel (freq n*h))

theorem delta_upper (n : ℕ) (x h : ℝ) :
    ‖delta (waveTerm n) x h‖ ≤ freq n*h^2 := by
  rw [delta_factor,waveTerm,norm_mul,norm_mul,norm_mul,invfreq_norm,wave_norm,mul_one,norm_sub_rev 1]
  have b := wave_delta (-(freq n*h))
  rw [abs_neg] at b
  calc
    _ ≤ (freq n)⁻¹ * (|freq n*h| * |freq n*h|) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (wave_delta _) b (norm_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (freq_pos n).le)
    _ = _ := by rw [← sq,sq_abs]; field_simp [(freq_pos n).ne'] <;> ring

theorem delta_main (n : ℕ) (x : ℝ) :
    ‖delta (waveTerm n) x (step n)‖ = 4/(freq n) := by
  have h : freq n * step n = π := by unfold step; field_simp [(freq_pos n).ne']
  have hp : wave (-π) = -1 := by have := wave_cancel π; rw [wave_pi,neg_one_mul] at this; linear_combination -this
  rw [delta_factor,h,wave_pi,hp,waveTerm,norm_mul,norm_mul,invfreq_norm,wave_norm,mul_one]
  norm_num; ring

theorem delta_after {n k : ℕ} (h : n < k) (x : ℝ) : delta (waveTerm k) x (step n) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
  have he : freq (n+1+j)*step n = ((2*(8*16^j) : ℕ) : ℝ)*π := by
    simp [freq,step,pow_add,pow_succ]
    field_simp
    ring
  rw [delta_factor,he,wave_nat,wave_pi,pow_mul]
  norm_num

/- At the half-period of the nth mode, every higher mode has zero second difference. -/
theorem rough_delta_lower (n : ℕ) (x : ℝ) : 1 / freq n ≤ ‖delta rough x (step n)‖ := by
  let h := step n
  have hr (y : ℝ) : Summable (fun k => waveTerm k y) := series_summable summ_invfreq y
  have heq : delta rough x h = ∑' k, delta (waveTerm k) x h := by
    unfold delta
    change ((∑' k, waveTerm k (x+h)) - (∑' k, waveTerm k x)) +
      ((∑' k, waveTerm k (x+ -h)) - (∑' k, waveTerm k x)) = _
    rw [← (hr _).tsum_sub (hr _),← (hr _).tsum_sub (hr _),← ((hr _).sub (hr _)).tsum_add ((hr _).sub (hr _))]
  rw [heq,tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => delta_after (by simpa using hk : n < k) x),Finset.sum_range_succ]
  have hu : ‖∑ k ∈ Finset.range n, delta (waveTerm k) x h‖ ≤ (∑ k ∈ Finset.range n, freq k)*h^2 := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => delta_upper k x h)
  have hs := geom_sum_mul (16 : ℝ) n
  change (∑ k ∈ Finset.range n, freq k)*(16-1) = freq n - 1 at hs
  have hp : π^2 < 16 := by nlinarith [pi_lt_four,pi_pos,sq_nonneg (4-π),mul_pos (sub_pos.mpr pi_lt_four) (show 0<4+π by positivity)]
  have hu' : ‖∑ k ∈ Finset.range n, delta (waveTerm k) x h‖ ≤ 2 / freq n := by
    apply hu.trans
    have hs' : (∑ k ∈ Finset.range n, freq k) ≤ freq n/15 := by linarith
    apply (mul_le_mul_of_nonneg_right hs' (sq_nonneg h)).trans
    dsimp [h,step]
    calc
      _ = (π^2/15)/freq n := by field_simp [(freq_pos n).ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (freq_pos n).le
  have hh' := norm_sub_le ((∑ k ∈ Finset.range n, delta (waveTerm k) x h) + delta (waveTerm n) x h)
    (∑ k ∈ Finset.range n, delta (waveTerm k) x h)
  rw [add_sub_cancel_left,delta_main] at hh'
  dsimp only [h] at hu' hh' ⊢
  simp only [div_eq_mul_inv,one_mul] at hu' hh' ⊢
  linarith [show 0 < (freq n)⁻¹ from inv_pos.mpr (freq_pos n)]

theorem rough_nondiff (x : ℝ) : ¬DifferentiableAt ℝ rough x := by
  intro hd
  have h0 : Tendsto step atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (16:ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul π
    change Tendsto (fun n : ℕ => π / (16:ℝ)^n) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,inv_pow,mul_zero] using hh
  have hp : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall fun n => (step_pos n).ne'⟩
  have hn : Tendsto (fun n => -(step n)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.neg,Eventually.of_forall fun n => neg_ne_zero.mpr (step_pos n).ne'⟩
  have a := hd.hasDerivAt.tendsto_slope_zero.comp hp
  have b := hd.hasDerivAt.tendsto_slope_zero.comp hn
  have hz : Tendsto (fun n => (step n)⁻¹ • delta rough x (step n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,delta,smul_add,inv_neg,neg_smul,sub_neg_eq_add,sub_self] using a.sub b
  have hnrm := hz.norm
  have hlim := ge_of_tendsto' hnrm (b := 1/π) (fun n => by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (step_pos n).le)]
    calc
      1/π = (step n)⁻¹ * (1 / freq n) := by unfold step; field_simp [(freq_pos n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (rough_delta_lower n x) (inv_nonneg.mpr (step_pos n).le))
  rw [norm_zero] at hlim
  exact (not_le_of_gt (by positivity : 0 < 1 / π)) hlim

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

def Half (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x-f y‖ ≤ C * √|x-y|

theorem bound_tsum {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ k, ‖f k‖ ≤ g k) : ‖∑' k, f k‖ ≤ ∑' k, g k := by
  have hz := (hg.of_norm_bounded h).norm
  exact (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum h hg)

variable {c : ℕ → ℂ} {M : ℝ}

theorem coeff_summable (hc : ∀ k, ‖c k‖ ≤ M*(scale k)⁻¹) :
    Summable (fun k => ‖c k‖) :=
  (scale_geom.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hc

theorem sum_scale_inv : ∑' k, (scale k)⁻¹ = 4/3 := by
  have h := tsum_geometric_of_lt_one (r := (4:ℝ)⁻¹) (by norm_num) (by norm_num)
  norm_num at h
  simpa only [scale,one_div,inv_pow] using h

theorem series_unif (hc : ∀ k, ‖c k‖ ≤ M*(scale k)⁻¹) (x : ℝ) :
    ‖series c x‖ ≤ M*(4/3) := by
  apply (series_bound (coeff_summable hc) x).trans
  simpa only [tsum_mul_left,sum_scale_inv] using (coeff_summable hc).tsum_le_tsum hc (scale_geom.mul_left M)

/- Split the increments at the frequency nearest the reciprocal distance. -/
theorem series_half (hM : 0 ≤ M) (hc : ∀ k, ‖c k‖ ≤ M*(scale k)⁻¹) :
    Half (series c) := by
  refine ⟨16*M,by positivity,fun x y => ?_⟩
  by_cases he : x=y
  · simp [he]
  let d := |x-y|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr he)
  have hroot := Real.sq_sqrt hd.le
  have hroot0 := Real.sqrt_nonneg d
  change ‖series c x-series c y‖ ≤ 16*M*√d
  by_cases hd1 : d ≤ 1
  · obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hd hd1 (by norm_num : 0 < (16:ℝ)⁻¹) (by norm_num)
    rw [inv_pow,pow_succ] at hlo
    rw [inv_pow] at hhi
    change d ≤ (freq n)⁻¹ at hhi
    change (freq n*16)⁻¹ < d at hlo
    have hs0 := sc_pos n
    have hq1 : scale n*√d ≤ 1 := by
      have hd' : d*freq n ≤ 1 := (le_div_iff₀ (freq_pos n)).mp (by simpa only [one_div] using hhi)
      rw [←sc_sq] at hd'
      by_contra! h
      nlinarith [show 1 < (scale n*√d)^2 by nlinarith [mul_pos (show 0<scale n*√d-1 by linarith) (show 0<scale n*√d+1 by linarith)], hroot]
    have hq2 : (scale n)⁻¹ ≤ 4*√d := by
      have hd' : 1 < d*(freq n*16) := (inv_lt_iff_one_lt_mul₀ (mul_pos (freq_pos n) (by norm_num) : 0 < freq n*16)).mp hlo
      rw [←sc_sq] at hd'
      apply (inv_le_iff_one_le_mul₀ hs0).mpr
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ 1-4*√d*scale n by linarith) (show 0 ≤ 1+4*√d*scale n by positivity), hroot]
    let term (k : ℕ) := c k * (wave (freq k*x)-wave (freq k*y))
    have hterm (k : ℕ) : ‖term k‖ ≤ 2*M*(scale k)⁻¹ := by
      dsimp [term]; rw [norm_mul]
      have hw := norm_sub_le (wave (freq k*x)) (wave (freq k*y))
      simp only [wave_norm] at hw
      calc
        _ ≤ (M*(scale k)⁻¹)*(1+1) := mul_le_mul (hc _) hw (norm_nonneg _) (mul_nonneg hM (inv_nonneg.mpr (sc_pos _).le))
        _ = _ := by ring
    have hf (k : ℕ) : ‖term k‖ ≤ (M*d)*scale k := by
      dsimp [term]; rw [norm_mul]
      have hw := wave_lip (freq k*x) (freq k*y)
      rw [← mul_sub,abs_mul,abs_of_pos (freq_pos k)] at hw
      calc
        _ ≤ (M*(scale k)⁻¹)*(freq k*d) := mul_le_mul (hc _) hw (norm_nonneg _) (mul_nonneg hM (inv_nonneg.mpr (sc_pos _).le))
        _ = _ := by rw [←sc_sq]; field_simp [(sc_pos k).ne']
    have hsum : Summable term := (scale_geom.mul_left (2*M)).of_norm_bounded hterm
    have eq : series c x-series c y = ∑' k, term k := by
      unfold series; rw [← (series_summable (coeff_summable hc) x).tsum_sub (series_summable (coeff_summable hc) y)]
      apply tsum_congr; intro k; dsimp [term]; ring
    have pre : ‖∑ k ∈ Finset.range n,term k‖ ≤ M*√d := by
      have hs := geom_sum_mul (4 : ℝ) n
      change (∑ k ∈ Finset.range n, scale k)*(4-1) = scale n-1 at hs
      have hns := sc_one n
      calc
        _ ≤ ∑ k ∈ Finset.range n, (M*d)*scale k := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hf k)
        _ = M*d*(∑ k ∈ Finset.range n, scale k) := (Finset.mul_sum ..).symm
        _ ≤ M*d*scale n := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM hd.le)
        _ ≤ M*√d := by
          calc
            _ = M*√d*(scale n*√d) := by linear_combination -(M*scale n)*hroot
            _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hM hroot0) (sub_nonneg.mpr hq1)]
    have post : ‖∑' k,term (k+n)‖ ≤ (2*M*(scale n)⁻¹)*(4/3) := by
      rw [← sum_scale_inv,← tsum_mul_left]
      apply bound_tsum (scale_geom.mul_left _); intro k
      apply (hterm (k+n)).trans
      rw [sc_add,mul_inv_rev]; exact le_of_eq (by ring)
    rw [eq,← hsum.sum_add_tsum_nat_add n]
    apply (norm_add_le _ _).trans
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hq2)]
  · have hu := (norm_sub_le (series c x) (series c y)).trans (add_le_add (series_unif hc x) (series_unif hc y))
    have hh : 1 ≤ √d := by nlinarith
    nlinarith [mul_nonneg hM (sub_nonneg.mpr hh)]

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Complex
open scoped Topology

def expo (a : ℝ) (n : ℕ) : ℂ := a + I * freq n
def symbol (a : ℝ) (n : ℕ) : ℂ := betaIntegral (expo a n + 1) (1/2)
def gam : ℂ := Gamma (1/2)
theorem gam_ne : gam ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
theorem gam_pos : 0 < ‖gam‖ := norm_pos_iff.mpr gam_ne
theorem expo_re (a : ℝ) (n : ℕ) : (expo a n).re = a := by simp [expo]

/- The two successive beta multipliers have an explicit product, so at least one is large enough. -/
theorem symbol_prod (n : ℕ) :
    (expo (1/2) n + 1) * (symbol (1/2) n * symbol 1 n) = gam^2 := by
  let s : ℂ := expo (1/2) n + 1
  have hs : 0 < s.re := by simp [s, expo_re]; norm_num
  have hhalf : 0 < (1/2 : ℂ).re := by norm_num
  have hs' : 0 < (s+1/2).re := by rw [add_re]; linarith
  have hs'' : 0 < (s+1).re := by rw [add_re,one_re]; linarith
  have he : expo 1 n + 1 = s + 1/2 := by dsimp [s,expo]; push_cast; ring
  have hsne : s ≠ 0 := fun h => (lt_irrefl (0:ℝ)) (by simpa [h] using hs)
  change s * (betaIntegral s (1/2) * betaIntegral (expo 1 n+1) (1/2)) = gam^2
  rw [he,betaIntegral_eq_Gamma_mul_div _ _ hs hhalf,betaIntegral_eq_Gamma_mul_div _ _ hs' hhalf,
    show s+1/2+1/2 = s+1 by ring,Gamma_add_one s hsne]
  unfold gam
  have hu := Gamma_ne_zero_of_re_pos hs
  have hv := Gamma_ne_zero_of_re_pos hs'
  generalize Gamma s = u, Gamma (s+1/2) = v, Gamma (1/2) = g at *
  field_simp

def big (n : ℕ) : ℝ := max ‖symbol (1/2) n‖ ‖symbol 1 n‖
theorem big_nn (n : ℕ) : 0 ≤ big n := (norm_nonneg _).trans (le_max_left _ _)
theorem big_lower (n : ℕ) : ‖gam‖ ≤ 2*(scale n*big n) := by
  have h := congrArg norm (symbol_prod n)
  simp only [norm_mul,norm_pow] at h
  have hn : ‖expo (1/2) n+1‖ ≤ 3*freq n := by
    apply (norm_add_le _ _).trans
    have he := norm_add_le ((1/2 : ℝ) : ℂ) (I*(freq n : ℂ))
    rw [norm_mul,norm_I,Complex.norm_of_nonneg (freq_pos n).le,one_mul] at he
    change ‖expo (1/2) n‖ ≤ _ at he
    norm_num at he ⊢
    linarith [freq_one n]
  have hb : ‖gam‖^2 ≤ 3*freq n * (big n * big n) := by
    rw [← h]
    exact mul_le_mul hn (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (big_nn _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) (freq_pos n).le)
  have hs : (scale n*big n)^2 = freq n*(big n*big n) := by rw [mul_pow,sc_sq]; ring
  nlinarith [sq_nonneg (scale n*big n),mul_nonneg (sc_pos n).le (big_nn n),norm_nonneg gam]

theorem big_pos (n : ℕ) : 0 < big n := by
  by_contra! h
  have hz := le_antisymm h (big_nn n)
  have := big_lower n
  rw [hz,mul_zero,mul_zero] at this
  exact (not_le_of_gt gam_pos) this

/- Assign each frequency to the larger multiplier and normalize its output coefficient. -/
def cA (n : ℕ) : ℂ :=
  if ‖symbol 1 n‖ ≤ ‖symbol (1/2) n‖ then (freq n : ℂ)⁻¹ / symbol (1/2) n else 0
def cB (n : ℕ) : ℂ :=
  if ‖symbol 1 n‖ ≤ ‖symbol (1/2) n‖ then 0 else (freq n : ℂ)⁻¹ / symbol 1 n
def coeffBound : ℝ := 2/‖gam‖
theorem cb_pos : 0 < coeffBound := div_pos (by norm_num) gam_pos

theorem invbound (n : ℕ) : (freq n)⁻¹ / big n ≤ coeffBound * (scale n)⁻¹ := by
  unfold coeffBound
  rw [← sc_sq]
  have := big_lower n
  have hh : 1/(scale n^2 * big n) ≤ 2/(scale n*‖gam‖) := by
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos (sc_pos n)) (big_pos n)) (mul_pos (sc_pos n) gam_pos)).mpr
    nlinarith [mul_le_mul_of_nonneg_right this (sc_pos n).le]
  convert hh using 1 <;> ring

theorem coeffs (n : ℕ) :
    ‖cA n‖ ≤ coeffBound * (scale n)⁻¹ ∧ ‖cB n‖ ≤ coeffBound * (scale n)⁻¹ ∧
      cA n * symbol (1/2) n + cB n * symbol 1 n = (freq n : ℂ)⁻¹ := by
  have h := invbound n
  have hpos := big_pos n
  have hn := Complex.norm_of_nonneg (freq_pos n).le
  have hnn : 0 ≤ coeffBound*(scale n)⁻¹ := mul_nonneg cb_pos.le (inv_nonneg.mpr (sc_pos n).le)
  by_cases hc : ‖symbol 1 n‖ ≤ ‖symbol (1/2) n‖
  · simp only [big,max_eq_left hc] at h hpos
    simp only [cA,cB,if_pos hc,norm_div,norm_inv,hn,norm_zero,zero_mul,mul_zero,zero_add,add_zero,div_mul_cancel₀ _ (norm_pos_iff.mp hpos)]
    exact ⟨h,hnn,trivial⟩
  · simp only [big,max_eq_right (le_of_not_ge hc)] at h hpos
    simp only [cA,cB,if_neg hc,norm_div,norm_inv,hn,norm_zero,zero_mul,mul_zero,zero_add,add_zero,div_mul_cancel₀ _ (norm_pos_iff.mp hpos)]
    exact ⟨hnn,h,trivial⟩

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

def power (b : Bool) : ℝ := if b then 1 else 1/2
def amplitude (b : Bool) (t : ℝ) : ℝ := if b then t else √t
def clip (t : ℝ) : ℝ := max (min t 1) 0
theorem clip_nn (t : ℝ) : 0 ≤ clip t := le_max_right _ _
theorem clip_le (t : ℝ) : clip t ≤ 1 := max_le (min_le_right _ _) zero_le_one
theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by simp [clip,min_eq_left ht.2,max_eq_left ht.1]
theorem clip_lip (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa using abs_min_sub_min_le_max x 1 y 1
theorem amp_nn (b : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ amplitude b x := by cases b <;> simp [amplitude,hx]
theorem amp_zero (b : Bool) : amplitude b 0 = 0 := by cases b <;> simp [amplitude]
theorem amp_le (b : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : amplitude b x ≤ √x := by
  cases b with
  | false => rfl
  | true =>
    change x ≤ √x
    rcases hx with ⟨h0,h1⟩
    nlinarith [Real.sq_sqrt h0,Real.sqrt_nonneg x,mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem amp_rpow (b : Bool) (x : ℝ) : amplitude b x = x^(power b) := by
  cases b <;> simp [power,amplitude,Real.sqrt_eq_rpow]
theorem amp_diff (b : Bool) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) :
    |amplitude b x-amplitude b y| ≤ √(x-y) := by
  have hx0 := hy.trans hxy
  have hdiff := sub_nonneg.mpr hxy
  have hw := Real.sq_sqrt hdiff
  have hw0 := Real.sqrt_nonneg (x-y)
  cases b with
  | false =>
    change |√x-√y| ≤ _
    have h := Real.sqrt_le_sqrt hxy
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt hx0,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr h)]
  | true =>
    change |x-y| ≤ _
    rw [abs_of_nonneg hdiff]
    nlinarith [mul_nonneg hdiff (show 0 ≤ 1-(x-y) by linarith)]

/- The powers of t compensate for the logarithmic change of variables at zero. -/
def input (b : Bool) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  (amplitude b (clip x) : ℂ) * series c (Real.log (clip x))

theorem input_half (b : Bool) {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    Half (input b c) := by
  obtain ⟨C,hC,hg⟩ := series_half cb_pos.le hc
  let B := coeffBound*(4/3)
  have hB : 0 ≤ B := mul_nonneg cb_pos.le (by norm_num)
  have hb (x : ℝ) : ‖series c x‖ ≤ B := series_unif hc x
  have aux {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) :
      ‖(amplitude b x : ℂ) * series c (Real.log x) -
        (amplitude b y : ℂ) * series c (Real.log y)‖ ≤ (B+C)*√(x-y) := by
    have hx0 := hy.trans hxy
    by_cases hz : y=0
    · subst y
      rw [amp_zero,Complex.ofReal_zero,zero_mul,sub_zero,sub_zero,norm_mul,Complex.norm_of_nonneg (amp_nn _ hx0)]
      have h := mul_le_mul (amp_le b ⟨hx0,hx⟩) (hb (Real.log x)) (norm_nonneg _) (Real.sqrt_nonneg x)
      nlinarith [mul_nonneg hC (Real.sqrt_nonneg x)]
    have hy0 := lt_of_le_of_ne hy (Ne.symm hz)
    have hxl := hy0.trans_le hxy
    have hlog := Real.log_le_sub_one_of_pos (div_pos hxl hy0)
    rw [Real.log_div hxl.ne' hy0.ne'] at hlog
    have hlog0 := sub_nonneg.mpr (Real.log_le_log hy0 hxy)
    have hd : y*(Real.log x - Real.log y) ≤ x-y := by
      have := (mul_le_mul_of_nonneg_right hlog hy)
      simp only [sub_mul,div_mul_cancel₀ _ hz,one_mul] at this
      linarith
    have hd' : √y * √|Real.log x-Real.log y| ≤ √(x-y) := by
      rw [abs_of_nonneg hlog0,←Real.sqrt_mul hy]
      exact Real.sqrt_le_sqrt hd
    rw [show (amplitude b x : ℂ)*series c (Real.log x)-(amplitude b y : ℂ)*series c (Real.log y) =
        ((amplitude b x-amplitude b y : ℝ):ℂ)*series c (Real.log x) +
        (amplitude b y : ℂ)*(series c (Real.log x)-series c (Real.log y)) by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_of_nonneg (amp_nn _ hy)]
    have h1 := mul_le_mul (amp_diff b hy hxy hx) (hb (Real.log x)) (norm_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul (amp_le b ⟨hy,hxy.trans hx⟩) (hg (Real.log x) (Real.log y)) (norm_nonneg _) (Real.sqrt_nonneg y)
    nlinarith [mul_le_mul_of_nonneg_left hd' hC]
  refine ⟨B+C,add_nonneg hB hC,fun x y => ?_⟩
  have bound : √|clip x-clip y| ≤ √|x-y| := Real.sqrt_le_sqrt (clip_lip x y)
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (add_nonneg hB hC))
  rcases le_total (clip y) (clip x) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux (clip_nn y) h (clip_le x)
  · rw [abs_sub_comm,norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux (clip_nn x) h (clip_le y)

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

def kernel (x t : ℝ) := (x-t)^(-(1/2):ℝ)
def measureAt (x : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 x)
def piece (b : Bool) (n : ℕ) (x t : ℝ) :=
  (amplitude b t : ℂ)*wave (freq n*Real.log t)*(kernel x t : ℂ)
def prim (b : Bool) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..x, input b c t / (((x-t)^(1/2:ℝ) : ℝ) : ℂ)

theorem aeAt (x : ℝ) : ∀ᵐ t ∂(measureAt x), t ∈ Ioc (0:ℝ) x := ae_restrict_mem measurableSet_Ioc
theorem ker_nonneg {x t : ℝ} (ht : t ≤ x) : 0 ≤ kernel x t := Real.rpow_nonneg (sub_nonneg.mpr ht) _
theorem ker_inv {x t : ℝ} (ht : t ≤ x) : kernel x t = ((x-t)^(1/2:ℝ))⁻¹ := Real.rpow_neg (sub_nonneg.mpr ht) _
theorem ker_int (x : ℝ) : Integrable (kernel x) (measureAt x) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := x) (b := 0) (by norm_num : -1 < -(1/2 : ℝ))).comp_sub_left x
  change IntegrableOn (fun t : ℝ => (x-t)^(-(1/2):ℝ)) (Ioc 0 x) volume
  simpa only [sub_self,sub_zero] using h.1

theorem piece_norm {x t : ℝ} (hx : x ≤ 1) (ht : t ∈ Ioc (0:ℝ) x) (b : Bool) (n : ℕ) :
    ‖piece b n x t‖ ≤ kernel x t := by
  have h0 := ht.1.le
  have h1 := ht.2.trans hx
  have h := amp_le b ⟨h0,h1⟩
  have hs : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  simp only [piece,norm_mul,wave_norm,mul_one,Complex.norm_of_nonneg (amp_nn _ h0),Complex.norm_of_nonneg (ker_nonneg ht.2)]
  exact mul_le_of_le_one_left (ker_nonneg ht.2) (h.trans hs)

theorem piece_int {x : ℝ} (hx : x ≤ 1) (b : Bool) (n : ℕ) : Integrable (piece b n x) (measureAt x) := by
  apply (ker_int x).mono'
  · unfold piece amplitude wave kernel; split <;> fun_prop
  · filter_upwards [aeAt x] with t ht using piece_norm hx ht b n

theorem phase_power (a : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (t:ℂ) ^ expo a n = (t^a : ℝ) * wave (freq n*Real.log t) := by
  rw [expo,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),←Complex.ofReal_cpow ht.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),← Complex.ofReal_log ht.le]
  unfold wave
  congr 2
  push_cast; ring

/- The scaled beta integral evaluates the fractional primitive of one Mellin mode. -/
theorem piece_integral {x : ℝ} (hx : 0 < x) (b : Bool) (n : ℕ) :
    (∫ t, piece b n x t ∂(measureAt x)) =
      ((x^(power b+1/2) : ℝ):ℂ) * wave (freq n*Real.log x) * symbol (power b) n := by
  have h := Complex.betaIntegral_scaled (expo (power b) n+1) (1/2) hx
  rw [intervalIntegral.integral_of_le hx.le] at h
  calc
    _ = ∫ t in Ioc (0:ℝ) x, (t:ℂ)^(expo (power b) n + 1 - 1) * ((x:ℂ)-t)^((1/2:ℂ)-1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only
      rw [add_sub_cancel_right,phase_power _ _ ht.1,show (1/2:ℂ)-1 = ((-(1/2):ℝ):ℂ) by push_cast; ring,
        ←Complex.ofReal_sub,←Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
      simp only [piece,amp_rpow,kernel]
    _ = _ := by
      rw [h,show expo (power b) n+1+1/2-1 = expo (power b+1/2) n by unfold expo; push_cast; ring,
        phase_power _ _ hx]
      rfl

theorem prim_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (b : Bool) {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    prim b c x = ((x^(power b+1/2) : ℝ):ℂ) *
      series (fun n => c n*symbol (power b) n) (Real.log x) := by
  let μ := measureAt x
  let f (n : ℕ) (t : ℝ) := c n * piece b n x t
  have hf (n : ℕ) : Integrable (f n) μ := (piece_int hx.2 b n).const_mul _
  have hnorm : Summable (fun n => ∫ t, ‖f n t‖ ∂μ) := by
    apply ((coeff_summable hc).mul_right (∫ t, kernel x t ∂μ)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    rw [←integral_const_mul]
    apply integral_mono_ae (hf n).norm ((ker_int x).const_mul _)
    filter_upwards [aeAt x] with t ht
    dsimp only [f]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (piece_norm hx.2 ht b n) (norm_nonneg _)
  rw [prim,intervalIntegral.integral_of_le hx.1.le]
  change (∫ t, input b c t / _ ∂μ) = _
  calc
    _ = ∫ t, ∑' n, f n t ∂μ := by
      apply integral_congr_ae
      filter_upwards [aeAt x] with t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.trans hx.2⟩
      unfold f piece input series
      rw [clip_eq ht',div_eq_mul_inv,←Complex.ofReal_inv,← ker_inv ht.2]
      rw [←tsum_mul_left,←tsum_mul_right]
      apply tsum_congr; intro n; ring
    _ = ∑' n, ∫ t, f n t ∂μ := (integral_tsum_of_summable_integral_norm hf hnorm).symm
    _ = _ := by
      unfold series
      rw [←tsum_mul_left]
      apply tsum_congr; intro n
      dsimp only [f,μ]; rw [integral_const_mul,piece_integral hx.1]
      ring

theorem input_int {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (b : Bool) {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    Integrable (fun t : ℝ => input b c t / (((x-t)^(1/2:ℝ) : ℝ):ℂ)) (measureAt x) := by
  apply ((ker_int x).const_mul (coeffBound*(4/3))).mono'
  · have hm : Measurable (series c) := by
      unfold series; apply Measurable.tsum; intro n; unfold wave; fun_prop
    apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · unfold input; apply Measurable.mul
      · cases b <;> simp [amplitude,clip] <;> fun_prop
      · exact hm.comp (Real.measurable_log.comp (by unfold clip; fun_prop))
    · fun_prop
  · filter_upwards [aeAt x] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.trans hx.2⟩
    have ha : amplitude b t ≤ 1 := (amp_le b ht').trans (by simpa using Real.sqrt_le_sqrt ht'.2)
    rw [div_eq_mul_inv,←Complex.ofReal_inv,←ker_inv ht.2]
    simp only [input,clip_eq ht',norm_mul,
      Complex.norm_of_nonneg (amp_nn _ ht.1.le),Complex.norm_of_nonneg (ker_nonneg ht.2)]
    apply mul_le_mul_of_nonneg_right _ (ker_nonneg ht.2)
    calc
      _ ≤ 1*(coeffBound*(4/3)) := mul_le_mul ha (series_unif hc _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

end
end FractionalExample

namespace FractionalExample
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

def realPrim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t / (x-t)^(1/2:ℝ)

def Assumption : Prop := ∀ f : ℝ → ℝ,
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0:ℝ), |f x - f y| ≤ C*|x-y|^(1/2:ℝ)) →
  ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), DifferentiableAt ℝ (realPrim f) x

theorem prim_parts {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (b : Bool) {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    prim b c x = (realPrim (fun t => (input b c t).re) x : ℂ) +
      (realPrim (fun t => (input b c t).im) x : ℂ)*Complex.I := by
  simp only [prim,realPrim,intervalIntegral.integral_of_le hx.1.le]
  have h := (integral_re_add_im (input_int hx b hc)).symm
  convert h using 1 <;> simp [measureAt,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.mul_im]

theorem prim_ae (h : Assumption) (b : Bool) {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ (prim b c) x := by
  obtain ⟨C,hC,hf⟩ := input_half b hc
  have hr := h (fun t => (input b c t).re) ⟨C,hC,fun x _ y _ => by
    rw [←Complex.sub_re,←Real.sqrt_eq_rpow]
    exact (Complex.abs_re_le_norm _).trans (hf x y)⟩
  have hi := h (fun t => (input b c t).im) ⟨C,hC,fun x _ y _ => by
    rw [←Complex.sub_im,←Real.sqrt_eq_rpow]
    exact (Complex.abs_im_le_norm _).trans (hf x y)⟩
  have incl : Ioo (0:ℝ) 1 ⊆ Ioi 0 := fun _ hx => hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset incl hr,ae_restrict_of_ae_restrict_of_subset incl hi,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hrx hix hx
  have r := Complex.differentiable_ofReal.differentiableAt.comp x hrx
  have i := Complex.differentiable_ofReal.differentiableAt.comp x hix
  apply (r.add (i.mul_const Complex.I)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using prim_parts ⟨hy.1,hy.2.le⟩ b hc

def normalized (b : Bool) (c : ℕ → ℂ) (x : ℝ) := prim b c x / ((x^(power b+1/2) : ℝ):ℂ)

theorem normprim_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (b : Bool) {c : ℕ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ coeffBound*(scale k)⁻¹) :
    normalized b c x = series (fun n => c n*symbol (power b) n) (Real.log x) := by
  rw [normalized,prim_eq hx b hc]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx.1 _).ne')

theorem normprim_diff {x : ℝ} (hx : 0 < x) (b : Bool) (c : ℕ → ℂ)
    (h : DifferentiableAt ℝ (prim b c) x) : DifferentiableAt ℝ (normalized b c) x := by
  have hs : DifferentiableAt ℝ (fun y : ℝ => (y^(power b+1/2) : ℝ)) x :=
    differentiableAt_id.rpow_const (Or.inl hx.ne')
  have hs' : DifferentiableAt ℝ (fun y : ℝ => ((y^(power b+1/2) : ℝ):ℂ)) x :=
    Complex.differentiable_ofReal.differentiableAt.comp x hs
  exact h.div hs' (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne')

theorem reassemble {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    rough (Real.log x) = normalized false cA x + normalized true cB x := by
  have hA (k : ℕ) := (coeffs k).1
  have hB (k : ℕ) := (coeffs k).2.1
  rw [normprim_eq hx false hA,normprim_eq hx true hB]
  have hbds (k : ℕ) :
      ‖cA k*symbol (power false) k‖ ≤ (freq k)⁻¹ ∧ ‖cB k*symbol (power true) k‖ ≤ (freq k)⁻¹ := by
    have h := (coeffs k).2.2
    change ‖cA k*symbol (1/2) k‖ ≤ _ ∧ ‖cB k*symbol 1 k‖ ≤ _
    have hn : ‖(freq k : ℂ)⁻¹‖ = (freq k)⁻¹ := invfreq_norm k
    have hzero : 0 ≤ (freq k)⁻¹ := inv_nonneg.mpr (freq_pos k).le
    by_cases hh : ‖symbol 1 k‖ ≤ ‖symbol (1/2) k‖
    · have hz : cB k = 0 := if_pos hh
      rw [hz,zero_mul,add_zero] at h
      rw [h,hz,zero_mul,norm_zero,hn]; exact ⟨le_rfl,hzero⟩
    · have hz : cA k = 0 := if_neg hh
      rw [hz,zero_mul,zero_add] at h
      rw [h,hz,zero_mul,norm_zero,hn]; exact ⟨hzero,le_rfl⟩
  have ha := freq_geom.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => (hbds k).1)
  have hb := freq_geom.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => (hbds k).2)
  rw [rough,series,series,series,←(series_summable ha (Real.log x)).tsum_add (series_summable hb _)]
  apply tsum_congr; intro k
  rw [←add_mul]
  exact congrArg (fun z : ℂ => z*wave (freq k*Real.log x)) (coeffs k).2.2.symm

/- At a common regular point of the four real primitives, their normalized sum would differentiate the rough series. -/
theorem no_assumption (h : Assumption) : False := by
  have ha := prim_ae h false (fun k => (coeffs k).1)
  have hb := prim_ae h true (fun k => (coeffs k).2.1)
  have hpos : (volume : Measure ℝ) (Ioo (0:ℝ) 1) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨x,hx,hA,hB⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ha.and hb)
  have hdiff := (normprim_diff hx.1 false cA hA).add (normprim_diff hx.1 true cB hB)
  have hlog : DifferentiableAt ℝ (fun y => rough (Real.log y)) x := by
    apply hdiff.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using reassemble ⟨hy.1,hy.2.le⟩
  have hd : DifferentiableAt ℝ ((fun y => rough (Real.log y)) ∘ Real.exp) (Real.log x) := by
    apply DifferentiableAt.comp
    · simpa only [Real.exp_log hx.1] using hlog
    · exact Real.differentiableAt_exp
  exact rough_nondiff (Real.log x) (by simpa [Function.comp_def] using hd)

end
end FractionalExample

theorem OMA.solution : type_of% @OMA.S_mo_476248.main := by
  intro h
  exact FractionalExample.no_assumption (h (1/2) (by norm_num) (by norm_num))
