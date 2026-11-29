import OMAStatements.S_mo_376888

open MeasureTheory OMA.S_mo_376888

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  let p : ℝ → ℝ := fun x => x / (1+x^2)
  have hd (x : ℝ) : HasDerivAt p ((1-x^2)/(1+x^2)^2) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2))
      (by change 1+x^2 ≠ 0; positivity)
    change HasDerivAt p ((1*(1+x^2)-x*(0+(2:ℝ)*x^1*1))/(1+x^2)^2) x at h
    rwa [show (1*(1+x^2)-x*(0+(2:ℝ)*x^1*1)) = 1-x^2 by ring] at h
  have hzero : p ⁻¹' {0} = {0} := by
    ext x
    simp [p, show 1+x^2 ≠ 0 by positivity]
  refine ⟨p, ⟨1, lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) ?_⟩, ?_,
    (by rw [hzero]; exact isCompact_singleton), 2/5, by norm_num, ?_⟩
  · intro x
    change ‖deriv p x‖ ≤ (1:ℝ)
    rw [(hd x).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1+x^2)^2),
      div_le_iff₀ (by positivity), one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x^2)]
  · filter_upwards [volume.ae_ne (1 : ℝ), volume.ae_ne (-1 : ℝ)] with x h1 h2
    rw [(hd x).deriv, abs_pos]
    apply div_ne_zero _ (by positivity)
    intro hx
    have hh : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with ha | ha
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  · rintro ⟨f,g,hf,hg,_,_,_,hr⟩
    have ha : (1/2 : ℝ) ∈ p ⁻¹' {2/5} := by norm_num [p]
    have hb : (2 : ℝ) ∈ p ⁻¹' {2/5} := by norm_num [p]
    have hx := hg ha
    have hy := hg hb
    rw [hzero] at hx hy
    have heq : g (1/2) = g 2 := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
    have hab := (hr ha).symm.trans ((congrArg f heq).trans (hr hb))
    norm_num at hab
