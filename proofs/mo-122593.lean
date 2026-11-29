import OMAStatements.S_mo_122593

open MeasureTheory Complex Set
open OMA.S_mo_122593
noncomputable section
namespace UniformMixture

def rect (a t : ℝ) : ℝ := (Icc (-a) a).indicator (fun _ ↦ 1) t
def weight (t : ℝ) : ℝ := (100000000*rect 1 t + rect 1000000 t)/202000000

lemma rect_abs (a t : ℝ) : rect a t = if |t| ≤ a then 1 else 0 := by
  simp [rect,Set.indicator,abs_le,Set.mem_Icc]

lemma rect_integrable (a : ℝ) : Integrable (rect a) := by
  exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma rect_int (a : ℝ) (ha : 0 ≤ a) : ∫ t, rect a t = 2*a := by
  rw [show rect a = (Icc (-a) a).indicator (fun _ ↦ (1:ℝ)) from rfl,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith)]
  simp
  ring

lemma weight_ok : (∀ t, 0 ≤ weight t) ∧ Integrable weight ∧ (∫ t,weight t) = 1 ∧
    (∀ t, weight (-t) = weight t) ∧ AntitoneOn weight (Ici 0) := by
  have hi := (rect_integrable 1).const_mul 100000000
  have hj := rect_integrable 1000000
  refine ⟨?_,(hi.add hj).div_const _,?_,?_,?_⟩
  · intro t
    unfold weight
    simp only [rect_abs]
    split_ifs <;> norm_num
  · unfold weight
    rw [integral_div,integral_add hi hj,integral_const_mul,rect_int _ (by norm_num),rect_int _ (by norm_num)]
    norm_num
  · simp [weight,rect_abs]
  · intro a ha b hb hab
    have h1 : 0 ≤ a := ha
    have h2 : 0 ≤ b := hb
    simp only [weight,rect_abs,abs_of_nonneg h1,abs_of_nonneg h2]
    split_ifs <;> norm_num <;> linarith

def ker (y t : ℝ) : ℂ := (⟨1,y-t⟩ : ℂ)⁻¹
def J (y a b : ℝ) : ℂ := ∫ t in a..b, ker y t

lemma cont (y : ℝ) : Continuous (ker y) := by
  apply Continuous.inv₀
  · change Continuous (fun t : ℝ ↦ (⟨1,y-t⟩ : ℂ))
    have he (t : ℝ) : (⟨1,y-t⟩ : ℂ) = 1+((y-t:ℝ):ℂ)*I := by apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  · intro t h
    exact one_ne_zero (congrArg Complex.re h : (1:ℝ)=0)

lemma kre (y t : ℝ) : (ker y t).re = 1/(1+(y-t)^2) := by
  simp [ker,Complex.inv_re,Complex.normSq_apply,pow_two]

lemma re_nonneg (y t : ℝ) : 0 ≤ (ker y t).re := by rw [kre]; positivity

lemma k_norm (y t : ℝ) : ‖ker y t‖ ≤ 1 := by
  have h : 1 ≤ ‖(⟨1,y-t⟩ : ℂ)‖ := Complex.re_le_norm (⟨1,y-t⟩ : ℂ)
  rw [ker,norm_inv]
  exact inv_le_one_of_one_le₀ h

lemma k_far (y t M : ℝ) (hm : 0 < M) (hd : M ≤ |y-t|) : ‖ker y t‖ ≤ 1/M := by
  rw [ker,norm_inv,one_div]
  apply inv_anti₀ hm
  exact hd.trans (Complex.abs_im_le_norm (⟨1,y-t⟩ : ℂ))

lemma Jre (y a b : ℝ) (hab : a ≤ b) :
    (J y a b).re = ∫ t in a..b, (ker y t).re := by
  rw [J,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact (integral_re ((cont y).intervalIntegrable a b).1).symm

lemma Jpos (y a b : ℝ) (hab : a ≤ b) : 0 ≤ (J y a b).re := by
  rw [Jre _ _ _ hab]
  exact intervalIntegral.integral_nonneg hab (fun t _ ↦ re_nonneg y t)

lemma Jlocal (y a b : ℝ) (ha : a ≤ y-1) (hb : y+1 ≤ b) : 1 ≤ (J y a b).re := by
  rw [Jre _ _ _ (by linarith)]
  have hmono : (∫ _t in y-1..y+1, (1/2:ℝ)) ≤ ∫ t in y-1..y+1, (ker y t).re := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ((Complex.continuous_re.comp (cont y)).intervalIntegrable _ _)
    intro t ht
    change 1/2 ≤ (ker y t).re
    rw [kre,le_div_iff₀ (by positivity)]
    obtain ⟨h1,h2⟩ := ht
    nlinarith [mul_nonneg (show 0 ≤ t-(y-1) by linarith) (show 0 ≤ y+1-t by linarith)]
  have hl : (∫ t in y-1..y+1, (ker y t).re) ≤ ∫ t in a..b, (ker y t).re := intervalIntegral.integral_mono_interval ha (by linarith : y-1 ≤ y+1) hb
    (Filter.Eventually.of_forall (re_nonneg y)) ((Complex.continuous_re.comp (cont y)).intervalIntegrable a b)
  calc
    _ = ∫ _t in y-1..y+1, (1/2:ℝ) := by simp; ring
    _ ≤ _ := hmono.trans hl

def raw (y : ℝ) : ℂ := 100000000*J y (-1) 1 + J y (-1000000) 1000000

lemma calc_disp (y : ℝ) : dispersion weight (1+(y:ℂ)*I) = raw y / 202000000 := by
  let cut (a : ℝ) := (Icc (-a) a).indicator (ker y)
  have hi (a : ℝ) : Integrable (cut a) := ((cont y).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have val (a : ℝ) (ha : 0 ≤ a) : (∫ t,cut a t) = J y (-a) a := by
    rw [show cut a = _ from rfl,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      J,intervalIntegral.integral_of_le (by linarith)]
  have hp (t : ℝ) : (weight t : ℂ)/(1+(y:ℂ)*I-(t:ℂ)*I) = (100000000*cut 1 t+cut 1000000 t)/202000000 := by
    have hden : 1+(y:ℂ)*I-(t:ℂ)*I = (⟨1,y-t⟩ : ℂ) := by apply Complex.ext <;> simp
    rw [hden]
    simp only [weight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul, rect, cut, Set.indicator, ker]
    split_ifs <;> push_cast <;> simp [div_eq_mul_inv] <;> ring
  simp only [dispersion,hp]
  rw [integral_div,integral_add ((hi 1).const_mul _) (hi _),integral_const_mul,val 1 (by norm_num),val _ (by norm_num)]
  rfl

lemma Jfar (y a b M : ℝ) (hm : 0<M) (hab : a≤b) (hd : ∀ t ∈ Ioc a b, M ≤ |y-t|) :
    ‖J y a b‖ ≤ (1/M)*(b-a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := ker y)
    (C := 1/M) (fun x hx ↦ k_far y x M hm (hd x (by simpa [uIoc_of_le hab] using hx)))
  simpa [J,abs_of_nonneg (sub_nonneg.mpr hab)] using h

lemma broad : ‖J 500000 (-1000000) 1000000‖ ≤ 4000 := by
  let f := ker 500000
  have h1 := Jfar 500000 (-1000000) 499000 1000 (by norm_num) (by norm_num) (by
    intro t ht; exact (by linarith [ht.2,le_abs_self (500000-t)]))
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 499000) (b := 501000)
    (f := f) (C := 1) (fun t _ ↦ k_norm _ _)
  have h3 := Jfar 500000 501000 1000000 1000 (by norm_num) (by norm_num) (by
    intro t ht; exact (by linarith [ht.1,neg_le_abs (500000-t)]))
  have hsum : J 500000 (-1000000) 499000 + (∫ t in (499000:ℝ)..501000, f t) +
      J 500000 501000 1000000 = J 500000 (-1000000) 1000000 := by
    unfold J
    dsimp only [f]
    rw [intervalIntegral.integral_add_adjacent_intervals,intervalIntegral.integral_add_adjacent_intervals] <;>
      exact (cont _).intervalIntegrable _ _
  rw [← hsum]
  apply (norm_add_le _ _).trans
  have hh := norm_add_le (J 500000 (-1000000) 499000) (∫ t in (499000:ℝ)..501000, f t)
  norm_num at h1 h2 h3
  linarith

lemma raw_bound : ‖raw 500000‖ ≤ 4500 := by
  have h := Jfar 500000 (-1) 1 400000 (by norm_num) (by norm_num) (by
    intro t ht; linarith [ht.2,le_abs_self (500000-t)])
  unfold raw
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  norm_num at h ⊢
  linarith [broad]

lemma raw_pos0 : 100000000 ≤ (raw 0).re := by
  simp only [raw,Complex.add_re,Complex.mul_re]
  norm_num
  linarith [Jlocal 0 (-1) 1 (by norm_num) (by norm_num),Jpos 0 (-1000000) 1000000 (by norm_num)]

lemma raw_posY : 1 ≤ (raw 500000).re := by
  simp only [raw,Complex.add_re,Complex.mul_re]
  norm_num
  linarith [Jpos 500000 (-1) 1 (by norm_num), Jlocal 500000 (-1000000) 1000000 (by norm_num) (by norm_num)]

end UniformMixture
open UniformMixture

theorem OMA.solution : type_of% @OMA.S_mo_122593.main := by
  intro h
  obtain ⟨h1,h2,h3,h4,h5⟩ := weight_ok
  have hv := h weight h1 h2 h3 h4 h5 500000
  have h0 := calc_disp 0
  norm_num at h0
  rw [h0] at hv
  norm_num only [Complex.ofReal_ofNat] at hv
  rw [show (1 + 500000*I : ℂ) = 1 + ((500000:ℝ):ℂ)*I by norm_num,calc_disp] at hv
  have scale (z : ℂ) : ((z/202000000)⁻¹).re = 202000000*(z.re/normSq z) := by
    rw [inv_div,div_eq_mul_inv,Complex.mul_re]
    norm_num [Complex.inv_re]
  rw [scale,scale] at hv
  let a := raw 0
  let b := raw 500000
  have ha : 100000000 ≤ a.re := raw_pos0
  have hb : 1 ≤ b.re := raw_posY
  have hn : ‖b‖ ≤ 4500 := raw_bound
  have ha0 : a≠0 := by intro he; norm_num [he] at ha
  have hb0 : b≠0 := by intro he; norm_num [he] at hb
  have haa := Complex.normSq_pos.mpr ha0
  have hbb := Complex.normSq_pos.mpr hb0
  have hineq : b.re/normSq b ≤ a.re/normSq a := by
    change 202000000*(b.re/normSq b) ≤ 202000000*(a.re/normSq a) at hv
    linarith
  have hleft : 1/a.re < b.re/normSq b := by
    rw [div_lt_div_iff₀ (by linarith) hbb]
    have hs := pow_le_pow_left₀ (norm_nonneg b) hn 2
    rw [Complex.sq_norm] at hs
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ b.re by linarith)]
  have hright : a.re/normSq a ≤ 1/a.re := by
    rw [div_le_div_iff₀ haa (by linarith),Complex.normSq_apply]
    nlinarith [sq_nonneg a.im]
  exact (not_lt_of_ge (hineq.trans hright)) hleft
end
