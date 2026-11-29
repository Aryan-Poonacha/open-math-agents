import OMAStatements.S_mo_382577

namespace SaddleDivergence
open Real Set Filter
open scoped Topology
noncomputable section
abbrev V := ℝ × ℝ
def U : Set V := {z | z.1 ≠ 0 ∨ -2*z.2 ≠ 0}
theorem op : IsOpen U := (isOpen_ne_fun continuous_fst continuous_const).union
  (isOpen_ne_fun (continuous_const.mul continuous_snd) continuous_const)
theorem dx (z : V) : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
theorem dy (z : V) : HasFDerivAt (fun w : V => -2*w.2)
    ((-2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd.const_mul _

theorem pde (ρ : V → ℝ) (z : V) (hd : DifferentiableAt ℝ ρ z)
    (hz : fderiv ℝ (fun w => ρ w*w.1) z (1,0) +
      fderiv ℝ (fun w => ρ w*(-2*w.2)) z (0,1) = 0) :
    fderiv ℝ ρ z (z.1,-2*z.2) = ρ z := by
  rw [fderiv_fun_mul hd (dx z).differentiableAt,fderiv_fun_mul hd (dy z).differentiableAt,
    (dx z).fderiv,(dy z).fderiv] at hz
  change ρ z*1+z.1*(fderiv ℝ ρ z (1,0))+(ρ z*(-2*1)+(-2*z.2)*(fderiv ℝ ρ z (0,1)))=0 at hz
  have h : (z.1,-2*z.2) = z.1 • ((1,0):V) + (-2*z.2) • ((0,1):V) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]; linarith

theorem contradiction_density (ρ : V → ℝ) (hp : ∀ z ∈ U, 0 < ρ z)
    (hd : ∀ z ∈ U, DifferentiableAt ℝ ρ z)
    (he : ∀ z ∈ U, fderiv ℝ ρ z (z.1,-2*z.2) = ρ z) : False := by
  have path (t : ℝ) : ρ (exp (-t),1) = exp (-t)*ρ (1,exp (-2*t)) := by
    let γ := fun s : ℝ => (exp (s-t),exp (-2*s))
    have mem (s : ℝ) : γ s ∈ U := Or.inl (exp_pos _).ne'
    have dγ (s : ℝ) : HasDerivAt γ ((γ s).1,-2*(γ s).2) s := by
      apply (((hasDerivAt_id s).sub_const t).exp.prodMk (((hasDerivAt_id s).const_mul (-2)).exp)).congr_deriv
      simp [γ,mul_comm]
    let F := fun s => exp (-s)*ρ (γ s)
    have df (s : ℝ) : HasDerivAt F 0 s := by
      apply (((hasDerivAt_id s).neg.exp).mul ((hd _ (mem s)).hasFDerivAt.comp_hasDerivAt s (dγ s))).congr_deriv
      rw [he _ (mem s)]
      simp
    have hc := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt) (fun s => (df s).deriv) 0 t
    simpa [F,γ] using hc
  have h₀ : (0,1) ∈ U := Or.inr (by norm_num)
  have h₁ : (1,0) ∈ U := Or.inl one_ne_zero
  have decay : Tendsto (fun t : ℝ => exp (-2*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have left := (hd _ h₀).continuousAt.tendsto.comp (tendsto_exp_neg_atTop_nhds_zero.prodMk_nhds
    (tendsto_const_nhds (x := (1:ℝ))))
  have right := tendsto_exp_neg_atTop_nhds_zero.mul ((hd _ h₁).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds decay))
  have lim : Tendsto (fun t : ℝ => ρ (exp (-t),1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,← path] using right
  exact (hp _ h₀).ne' (tendsto_nhds_unique left lim)
end
end SaddleDivergence

open SaddleDivergence in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382577.main) := by
  intro all
  obtain ⟨A,B,C,hc,hp,hdiv⟩ := all Prod.fst (fun w => -2*w.2) (fun k => ⟨by fun_prop,by fun_prop⟩)
    (fun z => by rw [(dx z).fderiv,(dy z).fderiv]; simp)
  let ρ := fun z => Real.sqrt (A z*C z-(B z)^2)
  have pos (z : V) (hz : z ∈ U) : 0<ρ z := Real.sqrt_pos.mpr (hp z hz).2
  have diff (z : V) (hz : z ∈ U) : DifferentiableAt ℝ ρ z := by
    have nh := op.mem_nhds hz
    obtain ⟨ha,hb,hc⟩ := hc 1
    exact ((((ha.differentiableOn_one z hz).differentiableAt nh).mul
      ((hc.differentiableOn_one z hz).differentiableAt nh)).sub
      (((hb.differentiableOn_one z hz).differentiableAt nh).pow 2)).sqrt (hp z hz).2.ne'
  exact contradiction_density ρ pos diff (fun z hz => pde ρ z (diff z hz) (hdiv z hz))
