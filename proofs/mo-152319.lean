import OMAStatements.S_mo_152319

open intervalIntegral Set

namespace OMA.S_mo_152319.Proof

theorem moment (n h c d : ℝ) (hn : 1 < n) (hh : 0 ≤ h) :
    (∫ t in 0..h, t^n * (c + d*t)) =
    c * h^(n+1)/(n+1) + d * h^(n+1+1)/(n+1+1) := by
  calc
    _ = ∫ t in 0..h, c*t^n + d*t^(n+1) := by
      apply integral_congr
      intro t ht
      have ht' : 0 ≤ t := (uIcc_of_le hh ▸ ht).1
      change t^n * (c+d*t) = c*t^n + d*t^(n+1)
      rw [Real.rpow_add_one' ht' (by linarith : n+1 ≠ 0)]
      ring
    _ = _ := by
      rw [integral_add ((intervalIntegrable_rpow' (by linarith : -1<n)).const_mul _)
        ((intervalIntegrable_rpow' (by linarith : -1<n+1)).const_mul _),
        integral_const_mul,integral_const_mul,integral_rpow (Or.inl (by linarith : -1<n)),
        integral_rpow (Or.inl (by linarith : -1<n+1)),Real.zero_rpow (by linarith : n+1 ≠ 0),
        Real.zero_rpow (by linarith : n+1+1 ≠ 0)]
      ring

end OMA.S_mo_152319.Proof

open OMA.S_mo_152319.Proof

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  let n := a+b-1
  have hn : 1 < n := by dsimp [n]; linarith
  let f (x y : ℝ) := (x-y)^n * (b*x + a*y)
  refine ⟨f,?_,?_,?_,?_⟩
  · apply ContDiff.contDiffOn
    have h : ContDiff ℝ 1 (fun u : ℝ ↦ u^n) := Real.contDiff_rpow_const_of_le (n := 1) (by norm_num; linarith)
    exact (h.comp (contDiff_fst.sub contDiff_snd)).mul
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
  · intro x _ _; simp [f,Real.zero_rpow (by linarith : n ≠ 0)]
  · intro x y _ hxy _
    rcases hxy.eq_or_lt with rfl|hlt
    · simp [f,Real.zero_rpow (by linarith : n ≠ 0)]
    let h := x-y
    have hh : 0 < h := sub_pos.mpr hlt
    have i1 : (∫ t in y..x, f t y) =
        (a+b)*y*h^(n+1)/(n+1) + b*h^(n+1+1)/(n+1+1) := by
      calc
        _ = ∫ t in y..x, (t-y)^n * ((a+b)*y+b*(t-y)) := by
          apply integral_congr; intro t _; dsimp [f]; ring
        _ = _ := by
          rw [integral_comp_sub_right (fun u : ℝ ↦ u^n*((a+b)*y+b*u)),sub_self]
          exact moment n h _ _ hn hh.le
    have i2 : (∫ t in y..x, f x t) =
        (a+b)*x*h^(n+1)/(n+1) + (-a)*h^(n+1+1)/(n+1+1) := by
      calc
        _ = ∫ t in y..x, (x-t)^n * ((a+b)*x+(-a)*(x-t)) := by
          apply integral_congr; intro t _; dsimp [f]; ring
        _ = _ := by
          rw [integral_comp_sub_left (fun u : ℝ ↦ u^n*((a+b)*x+(-a)*u)),sub_self]
          exact moment n h _ _ hn hh.le
    rw [i1,i2]
    change h^n*(b*x+a*y) = a/h*_ + b/h*_
    rw [Real.rpow_add_one hh.ne' n]
    have hs : a+b = n+1 := by dsimp [n]; ring
    rw [hs]
    field_simp [hh.ne',show n+1 ≠ 0 by linarith,show n+1+1 ≠ 0 by linarith]
    ring
  · rintro ⟨C,hC⟩
    have hbC : b = C := by simpa [f] using hC 1 0 (by norm_num) (by norm_num) (by norm_num)
    have he := hC (1/2) 0 (by norm_num) (by norm_num) (by norm_num)
    change _ = C * _ ^ n at he
    simp only [f,sub_zero,mul_zero,add_zero,← hbC] at he
    have hp := Real.rpow_pos_of_pos (by norm_num : 0 < (1/2 : ℝ)) n
    nlinarith [mul_pos (by linarith : 0 < b) hp]
