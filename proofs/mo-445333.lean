import OMAStatements.S_mo_445333

open OMA.S_mo_445333
namespace Rotation

private lemma recover (μ u : ℂ) : ((1-Complex.normSq μ : ℝ) : ℂ)*u =
    coframe μ u - μ * star (coframe μ u) := by
  apply Complex.ext <;> simp [coframe, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

private lemma expand (μ u : ℂ) : coframe μ u + μ * star (coframe μ u) =
    (1+(Complex.normSq μ : ℂ))*u + 2*μ*star u := by
  apply Complex.ext <;> simp [coframe, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

private lemma area (μ u v : ℂ) : (star (coframe μ u)*coframe μ v).im =
    (1-Complex.normSq μ)*(star u*v).im := by
  simp [coframe, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  <;> ring

end Rotation

open Rotation OMA.S_mo_445333 in
theorem OMA.solution : type_of% @OMA.S_mo_445333.main := by
  intro φ μ hμ j horth hlen hcw v
  by_cases hv : v = 0
  · simp [hv]
  let D := 1-Complex.normSq μ
  have hD : D ≠ 0 := sub_ne_zero.mpr hμ.symm
  let z := coframe μ v
  let w := coframe μ (j v)
  have hz : z ≠ 0 := by
    intro hz0
    have h := recover μ v
    change (D:ℂ)*v = z - μ*star z at h
    simp [hz0, hv, hD] at h
  have hre : (star z*w).re = 0 :=
    (mul_eq_zero.mp (horth v)).resolve_left (Real.exp_ne_zero _)
  have hsq : Complex.normSq w = Complex.normSq z := by
    have h := mul_left_cancel₀ (Real.exp_ne_zero (2*φ)) (hlen v)
    change (star w*w).re = (star z*z).re at h
    simpa [← Complex.normSq_eq_conj_mul_self] using h
  let a := (star z*w).im
  have harea : a = D*(star v*j v).im := area μ v (j v)
  have hsquare : a^2 = (Complex.normSq z)^2 := by
    have h : Complex.normSq (star z*w) = (Complex.normSq z)^2 := by
      simp [Complex.normSq_mul,hsq,Complex.star_def,pow_two]
    rw [Complex.normSq_apply,hre] at h
    simpa only [pow_two,zero_mul,zero_add] using h
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hw {s : ℝ} (hs : a = s * Complex.normSq z) : w = (s:ℂ)*Complex.I*z := by
    apply mul_left_cancel₀ (a := star z) (by simpa using hz)
    calc
      star z * w = (s:ℂ)*Complex.I*(Complex.normSq z:ℂ) := by
        apply Complex.ext
        · simpa [Complex.mul_re,Complex.mul_im] using hre
        · simpa [a,Complex.mul_re,Complex.mul_im] using hs
      _ = star z * ((s:ℂ)*Complex.I*z) := by
        rw [Complex.normSq_eq_conj_mul_self]
        change _ = (starRingEnd ℂ z) * _
        ring
  have hrec := recover μ (j v)
  change (D:ℂ)*j v = w - μ*star w at hrec
  rw [← expand]
  change j v = -Complex.I * (z+μ*star z) / (|D|:ℝ)
  apply (eq_div_iff (by exact_mod_cast abs_ne_zero.mpr hD)).2
  rcases lt_or_gt_of_ne hD with hd | hd
  · have hs : a = 1 * Complex.normSq z := by
      have ha : 0 < a := harea ▸ mul_pos_of_neg_of_neg hd (hcw v hv)
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsquare]
    rw [hw hs] at hrec
    simp [abs_of_neg hd,star_mul,Complex.star_def] at hrec ⊢
    linear_combination hrec
  · have hs : a = (-1) * Complex.normSq z := by
      have ha : a < 0 := harea ▸ mul_neg_of_pos_of_neg hd (hcw v hv)
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsquare]
    rw [hw hs] at hrec
    simp [abs_of_pos hd,star_mul,Complex.star_def] at hrec ⊢
    linear_combination hrec
