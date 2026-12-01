import OMAStatements.S_mo_202008
/- Source: https://mathoverflow.net/questions/202008. Johannes Trost’s comments
of 2015-04-05 cite known proofs, including Borwein, Bailey and Girgensohn
(2004, p. 265), after John A. Macdonald. Only the Lean formalization is this
submission’s own. Credit: @Aryan-Poonacha -/

open MeasureTheory Set Filter Topology
open OMA.S_mo_202008

namespace CubicIntegral
noncomputable section

/- The substitution t=ax/(1−x) puts the integral on the unit interval.
   The functions K₁ and K₂ are the first two parameter derivatives of K. -/
def A (x : ℝ) := x^3 + (1-x)^3
def B (z x : ℝ) := x^3 + (1-z)*(1-x)^3
def weight (z x : ℝ) := (A x)^(-(1/3) : ℝ) * (B z x)^(-(2/3) : ℝ)
def Q (z x : ℝ) := (1-x)^3 / B z x
def K (z x : ℝ) := x * weight z x
def K₁ (z x : ℝ) := (2/3)*Q z x*K z x
def K₂ (z x : ℝ) := (10/9)*(Q z x)^2*K z x
def J (z : ℝ) := ∫ x in (0:ℝ)..1, K z x
def J₁ (z : ℝ) := ∫ x in (0:ℝ)..1, K₁ z x
def J₂ (z : ℝ) := ∫ x in (0:ℝ)..1, K₂ z x

theorem A_pos (x : ℝ) : 0 < A x := by
  unfold A
  nlinarith [sq_nonneg (x-1/2)]

theorem B_pos {z x : ℝ} (hz : z < 1) (hx : x ∈ Icc 0 1) : 0 < B z x := by
  obtain ⟨hx0,hx1⟩ := hx
  unfold B
  rcases eq_or_lt_of_le hx1 with rfl | h
  · norm_num
  · have h' : 0 < (1-z)*(1-x)^3 := by positivity
    positivity

theorem K_cont {z x : ℝ} (hz : z < 1) (hx : x ∈ Icc 0 1) :
    ContinuousAt (fun p : ℝ × ℝ => K p.1 p.2) (z,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => K₁ p.1 p.2) (z,x) ∧
    ContinuousAt (fun p : ℝ × ℝ => K₂ p.1 p.2) (z,x) := by
  have ha := (A_pos x).ne'
  have hb := (B_pos hz hx).ne'
  have hA : ContinuousAt (fun p : ℝ × ℝ => A p.2) (z,x) := by unfold A; fun_prop
  have hB : ContinuousAt (fun p : ℝ × ℝ => B p.1 p.2) (z,x) := by unfold B; fun_prop
  unfold K₁ K₂ K Q weight
  constructor
  · fun_prop (disch := first | exact Or.inl ha | exact Or.inl hb | assumption)
  constructor <;> fun_prop (disch := first | exact Or.inl ha | exact Or.inl hb | assumption)

theorem K_deriv {z x : ℝ} (hz : z < 1) (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun y => K y x) (K₁ z x) z ∧
    HasDerivAt (fun y => K₁ y x) (K₂ z x) z := by
  have hb := (B_pos hz hx).ne'
  have hB : HasDerivAt (fun y => B y x) (-(1-x)^3) z := by
    apply ((hasDerivAt_const z (x^3)).add
      (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).mul_const ((1-x)^3))).congr_deriv
    ring
  have hW := hB.rpow_const (p := -(2/3 : ℝ)) (Or.inl hb)
  have hK : HasDerivAt (fun y => K y x) (K₁ z x) z := by
    apply ((hW.const_mul ((A x)^(-(1/3) : ℝ))).const_mul x).congr_deriv
    rw [Real.rpow_sub_one hb]
    unfold K₁ Q K weight
    ring
  have hQ := (hasDerivAt_const z ((1-x)^3)).div hB hb
  refine ⟨hK,?_⟩
  apply ((hQ.const_mul (2/3 : ℝ)).mul hK).congr_deriv
  unfold K₂ K₁ Q
  simp only [Pi.div_apply]
  field_simp
  ring

theorem fiber_cont {F : ℝ → ℝ → ℝ}
    (hc : ∀ z < 1, ∀ x ∈ Icc 0 1, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (z,x))
    {z : ℝ} (hz : z < 1) : ContinuousOn (F z) (Icc 0 1) := by
  intro x hx
  exact ((hc z hz x hx).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem differentiate {F D : ℝ → ℝ → ℝ}
    (hc : ∀ z < 1, ∀ x ∈ Icc 0 1, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (z,x))
    (hd : ∀ z < 1, ∀ x ∈ Icc 0 1, ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (z,x))
    (hder : ∀ z < 1, ∀ x ∈ Icc 0 1, HasDerivAt (fun y => F y x) (D z x) z)
    {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun y => ∫ x in (0:ℝ)..1, F y x) (∫ x in (0:ℝ)..1, D z x) z := by
  let S := Icc (z-1) ((z+1)/2)
  have hS : S ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  have hzS {y : ℝ} (hy : y ∈ S) : y < 1 := by linarith [hy.2]
  have H : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (S ×ˢ Icc 0 1) :=
    fun p hp => (hd _ (hzS hp.1) _ hp.2).continuousWithinAt
  obtain ⟨c,hc'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn H
  have Hmem {x : ℝ} (h : x ∈ uIoc 0 1) : x ∈ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one] at h
    exact Ioc_subset_Icc_self h
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := S) (bound := fun _ => c) hS ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hS] with y hy
    exact ((fiber_cont hc (hzS hy)).mono (fun _ h => Hmem h)).aestronglyMeasurable measurableSet_uIoc
  · exact (fiber_cont hc hz).intervalIntegrable_of_Icc zero_le_one
  · exact ((fiber_cont hd hz).mono (fun _ h => Hmem h)).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun x hx y hy => hc' (y,x) ⟨hy,Hmem hx⟩
  · exact Eventually.of_forall fun x hx y hy => hder y (hzS hy) x (Hmem hx)

theorem J_deriv {z : ℝ} (hz : z < 1) : HasDerivAt J (J₁ z) z ∧ HasDerivAt J₁ (J₂ z) z :=
  ⟨differentiate (fun _ h _ hx => (K_cont h hx).1) (fun _ h _ hx => (K_cont h hx).2.1)
    (fun _ h _ hx => (K_deriv h hx).1) hz,
   differentiate (fun _ h _ hx => (K_cont h hx).2.1) (fun _ h _ hx => (K_cont h hx).2.2)
    (fun _ h _ hx => (K_deriv h hx).2) hz⟩

theorem J_pos {z : ℝ} (hz : z < 1) : 0 < J z := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((fiber_cont (fun _ h _ hx => (K_cont h hx).1) hz).intervalIntegrable_of_Icc zero_le_one) _ zero_lt_one
  intro x hx
  have ha := A_pos x
  have hb := B_pos hz (Ioo_subset_Icc_self hx)
  have hx' := hx.1
  unfold K weight
  positivity

end
end CubicIntegral


namespace CubicIntegral
noncomputable section

/- Integrating this derivative kills the boundary terms and gives the
   hypergeometric differential equation for J. -/
def certificate (z x : ℝ) := (2/9)*x^2*(1-x)*A x / B z x * weight z x
def odeKernel (z x : ℝ) := z*(1-z)*K₂ z x + (1-2*z)*K₁ z x - (2/9)*K z x

set_option maxHeartbeats 1200000 in
theorem certificate_deriv {z x : ℝ} (hz : z < 1) (hx : x ∈ Icc 0 1) :
    HasDerivAt (certificate z) (odeKernel z x) x := by
  have ha := (A_pos x).ne'
  have hb := (B_pos hz hx).ne'
  have h1 : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    exact ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have hA := ((hasDerivAt_id x).pow 3).add (h1.pow 3)
  have hB := ((hasDerivAt_id x).pow 3).add ((h1.pow 3).const_mul (1-z))
  change HasDerivAt A _ x at hA
  change HasDerivAt (B z) _ x at hB
  have hW := (hA.rpow_const (p := -(1/3 : ℝ)) (Or.inl ha)).mul
    (hB.rpow_const (p := -(2/3 : ℝ)) (Or.inl hb))
  apply (((((((hasDerivAt_id x).pow 2).const_mul (2/9:ℝ)).mul h1).mul hA).div hB hb).mul hW).congr_deriv
  rw [Real.rpow_sub_one ha, Real.rpow_sub_one hb]
  unfold odeKernel K₂ K₁ K Q weight
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp [ha,hb]
  unfold A B
  ring

theorem J_ode {z : ℝ} (hz : z < 1) :
    z*(1-z)*J₂ z + (1-2*z)*J₁ z - (2/9)*J z = 0 := by
  have h0 := (fiber_cont (fun _ h _ hx => (K_cont h hx).1) hz).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have h1 := (fiber_cont (fun _ h _ hx => (K_cont h hx).2.1) hz).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have h2 := (fiber_cont (fun _ h _ hx => (K_cont h hx).2.2) hz).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := certificate z) (f' := odeKernel z) (a := 0) (b := 1)
    (fun x hx => certificate_deriv hz (by simpa [uIcc_of_le zero_le_one] using hx))
    (((h2.const_mul _).add (h1.const_mul _)).sub (h0.const_mul _))
  simpa [odeKernel, intervalIntegral.integral_sub ((h2.const_mul _).add (h1.const_mul _)) (h0.const_mul _),
    intervalIntegral.integral_add (h2.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, certificate,J,J₁,J₂] using H

end
end CubicIntegral


namespace CubicIntegral
noncomputable section

/- These two changes of parameter transform the differential equation for J
   into the same equation, with leading coefficient P. -/
def H (k : ℝ) := 1+2*k
def Z (k : ℝ) := 1-((1-k)/H k)^3
def Z₁ (k : ℝ) := 9*(1-k)^2/(H k)^4
def Z₂ (k : ℝ) := -18*(1-k)/(H k)^4 - 72*(1-k)^2/(H k)^5
def F (k : ℝ) := J (Z k) / H k
def F₁ (k : ℝ) := J₁ (Z k)*Z₁ k/H k - 2*J (Z k)/(H k)^2
def F₂ (k : ℝ) := J₂ (Z k)*(Z₁ k)^2/H k + J₁ (Z k)*Z₂ k/H k -
  4*J₁ (Z k)*Z₁ k/(H k)^2 + 8*J (Z k)/(H k)^3
def G (k : ℝ) := J (k^3)
def G₁ (k : ℝ) := J₁ (k^3)*(3*k^2)
def G₂ (k : ℝ) := J₂ (k^3)*(3*k^2)^2 + J₁ (k^3)*(6*k)
def P (k : ℝ) := k*(1-k^3)

theorem domain {k : ℝ} (hk : k ∈ Ioo (-(1/2)) 1) :
    0 < H k ∧ Z k < 1 ∧ k^3 < 1 := by
  obtain ⟨hl,hr⟩ := hk
  have hh : 0 < H k := by unfold H; linarith
  have hq : 0 < (1-k)/H k := div_pos (by linarith) hh
  refine ⟨hh,by unfold Z; linarith [pow_pos hq 3],?_⟩
  have hpos : 0 < k^2+k+1 := by nlinarith [sq_nonneg (k+1/2)]
  nlinarith [mul_pos (sub_pos.mpr hr) hpos]

theorem transform_derivs {k : ℝ} (hk : k ∈ Ioo (-(1/2)) 1) :
    HasDerivAt F (F₁ k) k ∧ HasDerivAt F₁ (F₂ k) k ∧
    HasDerivAt G (G₁ k) k ∧ HasDerivAt G₁ (G₂ k) k := by
  obtain ⟨hh,hz,hg⟩ := domain hk
  have hn := hh.ne'
  have hH : HasDerivAt H 2 k := by
    apply ((hasDerivAt_const k (1:ℝ)).add ((hasDerivAt_id k).const_mul 2)).congr_deriv
    ring
  have hL : HasDerivAt (fun t : ℝ => 1-t) (-1) k :=
    ((hasDerivAt_const k (1:ℝ)).sub (hasDerivAt_id k)).congr_deriv (by norm_num)
  have hZ : HasDerivAt Z (Z₁ k) k := by
    apply ((hasDerivAt_const k (1:ℝ)).sub (((hL.div hH hn).pow 3))).congr_deriv
    simp only [Pi.div_apply]
    unfold Z₁
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hn]
    unfold H
    ring
  have hZ₁ : HasDerivAt Z₁ (Z₂ k) k := by
    apply (((hL.pow 2).const_mul 9).div (hH.pow 4) (pow_ne_zero _ hn)).congr_deriv
    simp only [Pi.pow_apply]
    unfold Z₂
    field_simp [hn]
    ring
  have hJ := (J_deriv hz).1.comp k hZ
  have hJ₁ := (J_deriv hz).2.comp k hZ
  have hcube : HasDerivAt (fun t : ℝ => t^3) (3*k^2) k := by
    apply ((hasDerivAt_id k).pow 3).congr_deriv
    simp
  have h3 : HasDerivAt (fun t : ℝ => 3*t^2) (6*k) k := by
    apply (((hasDerivAt_id k).pow 2).const_mul 3).congr_deriv
    simp; ring
  refine ⟨?_,?_,?_,?_⟩
  · apply (hJ.div hH hn).congr_deriv
    unfold F₁
    simp only [Function.comp_apply]
    field_simp [hn]
  · apply (((hJ₁.mul hZ₁).div hH hn).sub ((hJ.const_mul 2).div (hH.pow 2) (pow_ne_zero _ hn))).congr_deriv
    unfold F₂
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [hn]
    ring
  · exact ((J_deriv hg).1.comp (h := fun t : ℝ => t^3) k hcube)
  · apply (((J_deriv hg).2.comp (h := fun t : ℝ => t^3) k hcube).mul h3).congr_deriv
    unfold G₂
    simp only [Function.comp_apply]
    ring

set_option maxHeartbeats 800000 in
theorem transformed_odes {k : ℝ} (hk : k ∈ Ioo (-(1/2)) 1) :
    P k*F₂ k + (1-4*k^3)*F₁ k - 2*k^2*F k = 0 ∧
    P k*G₂ k + (1-4*k^3)*G₁ k - 2*k^2*G k = 0 := by
  obtain ⟨hh,hz,hg⟩ := domain hk
  constructor
  · calc
      _ = 9*(1-k)^2/(H k)^3 * (Z k*(1-Z k)*J₂ (Z k) +
            (1-2*Z k)*J₁ (Z k) - (2/9)*J (Z k)) := by
          unfold F₂ F₁ F P Z₁ Z₂
          generalize J₂ (Z k) = a
          generalize J₁ (Z k) = b
          generalize J (Z k) = c
          unfold Z
          field_simp [hh.ne']
          unfold H
          ring
      _ = 0 := by rw [J_ode hz,mul_zero]
  · calc
      _ = 9*k^2 * ((k^3)*(1-k^3)*J₂ (k^3)+(1-2*k^3)*J₁ (k^3)-(2/9)*J (k^3)) := by
          unfold P G₂ G₁ G
          ring
      _ = 0 := by rw [J_ode hg,mul_zero]

theorem transformation {k : ℝ} (hk : k ∈ Ioo (-(1/2)) 1) : F k = G k := by
  let U : Set ℝ := Ioo (-(1/2)) 1
  have hz : (0:ℝ) ∈ U := by dsimp [U]; constructor <;> norm_num
  have constancy {f : ℝ → ℝ} (h : ∀ t ∈ U, HasDerivAt f 0 t) {a : ℝ} (ha : a ∈ U) :
      f a = f 0 := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
        (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (h t ht).deriv) ha hz
  -- The equation makes P times the Wronskian constant, and P vanishes at zero.
  let W (t : ℝ) := F₁ t*G t - F t*G₁ t
  have hW (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun y => P y*W y) 0 t := by
    obtain ⟨hf,hf₁,hg,hg₁⟩ := transform_derivs ht
    obtain ⟨hF,hG⟩ := transformed_odes ht
    have hP : HasDerivAt P (1-4*t^3) t := by
      apply ((hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 3))).congr_deriv
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring
    apply (hP.mul ((hf₁.mul hg).sub (hf.mul hg₁))).congr_deriv
    simp only [Pi.sub_apply,Pi.mul_apply]
    linear_combination G t*hF - F t*hG
  have hw (t : ℝ) (ht : t ∈ U) : W t = 0 := by
    rcases eq_or_ne t 0 with rfl | ht0
    · obtain ⟨hf,hg⟩ := transformed_odes hz
      norm_num [P] at hf hg
      simp [W,hf,hg]
    · have H := constancy hW ht
      change P t*W t = P 0*W 0 at H
      have hp : P t ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr (domain ht).2.2.ne')
      exact (mul_eq_zero.mp (H.trans (by simp [P]))).resolve_left hp
  have ratio (t : ℝ) (ht : t ∈ U) : HasDerivAt (fun y => F y/G y) 0 t := by
    obtain ⟨hf,_,hg,_⟩ := transform_derivs ht
    have hn : G t ≠ 0 := (J_pos (domain ht).2.2).ne'
    apply (hf.div hg hn).congr_deriv
    rw [show F₁ t*G t-F t*G₁ t=0 from hw t ht,zero_div]
  have h := constancy ratio hk
  have hg0 : J 0 ≠ 0 := (J_pos (by norm_num)).ne'
  have h0 : F 0/G 0 = 1 := by simp [F,G,H,Z,hg0]
  exact (div_eq_one_iff_eq (J_pos (domain hk).2.2).ne').mp (h.trans h0)

end
end CubicIntegral


namespace CubicIntegral
noncomputable section

set_option maxHeartbeats 800000 in
theorem kernel_change {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo 0 1) :
    |a/(1-x)^2| • integrand (a,b) (a*x/(1-x)) =
      (1/a)*K (1-(b/a)^3) x := by
  let r := a/(1-x)
  let z := 1-(b/a)^3
  have hx1 : 0 < 1-x := by linarith [hx.2]
  have hr : 0 < r := div_pos ha hx1
  have hz : z < 1 := by dsimp [z]; linarith [pow_pos (div_pos hb ha) 3]
  have hA := A_pos x
  have hB := B_pos hz (Ioo_subset_Icc_self hx)
  have ea : (a*x/(1-x))^3+a^3 = r^3*A x := by
    dsimp [r,A]; field_simp
  have eb : (a*x/(1-x))^3+b^3 = r^3*B z x := by
    dsimp [r,B,z]; field_simp; ring
  have den : ((r^3*A x)*(r^3*B z x)^2)^(1/3:ℝ) =
      r^3*(A x)^(1/3:ℝ)*(B z x)^(2/3:ℝ) := by
    rw [show (r^3*A x)*(r^3*B z x)^2 = (r^9*A x)*(B z x)^2 by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hA.le,
      ← Real.rpow_natCast_mul hr.le 9,← Real.rpow_natCast_mul hB.le 2]
    norm_num
  change |a/(1-x)^2| * (a*x/(1-x) / (((a*x/(1-x))^3+a^3)*((a*x/(1-x))^3+b^3)^2)^(1/3:ℝ)) =
    (1/a)*(x*((A x)^(-(1/3):ℝ)*(B z x)^(-(2/3):ℝ)))
  rw [abs_of_pos (by positivity),ea,eb,den,Real.rpow_neg hA.le,Real.rpow_neg hB.le]
  dsimp [r]
  field_simp [hx1.ne',ha.ne',(Real.rpow_pos_of_pos hA (1/3:ℝ)).ne',(Real.rpow_pos_of_pos hB (2/3:ℝ)).ne']

theorem normalized {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (integrand (a,b)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), integrand (a,b) t) = J (1-(b/a)^3)/a := by
  let φ (x : ℝ) := a*x/(1-x)
  let D (x : ℝ) := a/(1-x)^2
  let z := 1-(b/a)^3
  have hz : z < 1 := by dsimp [z]; linarith [pow_pos (div_pos hb ha) 3]
  have derivφ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt φ (D x) (Ioo 0 1) x := by
    intro x hx
    have hn : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
    apply HasDerivAt.hasDerivWithinAt
    apply (((hasDerivAt_id x).const_mul a).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) hn).congr_deriv
    simp only [Pi.sub_apply,id_eq]
    dsimp [D]
    ring
  have inj : InjOn φ (Ioo 0 1) := by
    intro x hx y hy he
    dsimp [φ] at he
    have e := (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne').mp he
    apply mul_left_cancel₀ ha.ne'
    linarith only [show a*x-a*y = a*x*(1-y)-a*y*(1-x) by ring, e]
  have imageφ : φ '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact div_pos (mul_pos ha hx.1) (sub_pos.mpr hx.2)
    · intro ht
      change 0 < t at ht
      have hp := add_pos ha ht
      refine ⟨t/(a+t), ⟨div_pos ht hp,(div_lt_one hp).mpr (by linarith)⟩,?_⟩
      dsimp [φ]
      field_simp
      simp [ha.ne']
  have hEq : EqOn (fun x => |D x| • integrand (a,b) (φ x)) (fun x => (1/a)*K z x) (Ioo 0 1) :=
    fun _ hx => kernel_change ha hb hx
  have hi : IntegrableOn (fun x => (1/a)*K z x) (Ioo 0 1) :=
    IntegrableOn.mono_set (((fiber_cont (fun _ h _ hx => (K_cont h hx).1) hz).integrableOn_Icc (μ := volume)).const_mul _) Ioo_subset_Icc_self
  constructor
  · rw [← imageφ, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo derivφ inj]
    exact hi.congr_fun hEq.symm measurableSet_Ioo
  · rw [← imageφ,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo derivφ inj,
      setIntegral_congr_fun measurableSet_Ioo hEq,integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [J,z]
    ring

theorem one_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (cubicStep (a,b)).1 ∧ 0 < (cubicStep (a,b)).2 ∧
    (∫ t in Ioi (0:ℝ), integrand (a,b) t) = ∫ t in Ioi (0:ℝ), integrand (cubicStep (a,b)) t := by
  let c := (a+2*b)/3
  let e := (((a^2+a*b+b^2)*b)/3)^(1/3:ℝ)
  let k := (a-b)/(a+2*b)
  have hc : 0 < c := by dsimp [c]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨hc,he,?_⟩
  have hp : 0 < a+2*b := by positivity
  have hk : k ∈ Ioo (-(1/2)) 1 := by
    constructor
    · apply (lt_div_iff₀ hp).2; linarith
    · apply (div_lt_one hp).2; linarith
  have hH : H k = a/c := by dsimp [H,k,c]; field_simp; ring
  have hz : Z k = 1-(b/a)^3 := by
    unfold Z
    rw [hH]
    dsimp [k,c]; field_simp; ring
  have he3 : e^3 = ((a^2+a*b+b^2)*b)/3 := by
    dsimp [e]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have h3 : 1-(e/c)^3 = k^3 := by
    rw [div_pow,he3]
    dsimp [k,c]; field_simp; ring
  change (∫ t in Ioi (0:ℝ), integrand (a,b) t) = ∫ t in Ioi (0:ℝ), integrand (c,e) t
  rw [(normalized ha hb).2,(normalized hc he).2,h3,← hz]
  have h := transformation hk
  change J (Z k)/H k = J (k^3) at h
  rw [← h,hH]
  field_simp

end
end CubicIntegral

theorem OMA.solution : type_of% @OMA.S_mo_202008.main := by
  intro a b ha hb n
  have hpos (m : ℕ) : 0 < ((cubicStep^[m]) (a,b)).1 ∧ 0 < ((cubicStep^[m]) (a,b)).2 := by
    induction m with
    | zero => exact ⟨ha,hb⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(CubicIntegral.one_step ih.1 ih.2).1,(CubicIntegral.one_step ih.1 ih.2).2.1⟩
  have h := hpos n
  have h' := hpos (n+1)
  refine ⟨(CubicIntegral.normalized h.1 h.2).1,(CubicIntegral.normalized h'.1 h'.2).1,?_⟩
  simpa only [Function.iterate_succ_apply'] using (CubicIntegral.one_step h.1 h.2).2.2
