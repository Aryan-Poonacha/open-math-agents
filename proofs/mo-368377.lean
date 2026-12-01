import OMAStatements.S_mo_368377

namespace ShrinkingExample
open Set Complex

/-- Inversion takes this region between two internally tangent circles to a vertical strip. -/
def domain : Set ℂ := {z | normSq z < z.re ∧ z.re < 3 * normSq z}

lemma domain_open : IsOpen domain :=
  (isOpen_lt continuous_normSq continuous_re).inter
    (isOpen_lt continuous_re (continuous_const.mul continuous_normSq))

lemma weak_ineq {z : ℂ} (hz : z ∈ closure domain) :
    normSq z ≤ z.re ∧ z.re ≤ 3 * normSq z := by
  exact closure_minimal (t := {w : ℂ | normSq w ≤ w.re ∧ w.re ≤ 3 * normSq w})
    (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_normSq continuous_re).inter
      (isClosed_le continuous_re (continuous_const.mul continuous_normSq))) hz

lemma nonzero {z : ℂ} (hz : z ∈ domain) : z ≠ 0 := by
  rintro rfl
  simpa using hz.1

lemma inv_strip {z : ℂ} (hz : z ≠ 0) :
    z ∈ domain ↔ 1 < z⁻¹.re ∧ z⁻¹.re < 3 := by
  have hp := normSq_pos.mpr hz
  simp only [domain, mem_ofPred_eq, inv_re, lt_div_iff₀ hp, div_lt_iff₀ hp, one_mul]

lemma domain_connected : IsConnected domain := by
  let strip : Set ℂ := {w | 1 < w.re ∧ w.re < 3}
  have hc : Convex ℝ strip :=
    (convex_halfSpace_gt reLm.isLinear 1).inter (convex_halfSpace_lt reLm.isLinear 3)
  have hn : strip.Nonempty := ⟨2, by norm_num [strip]⟩
  have hnz {w : ℂ} (hw : w ∈ strip) : w ≠ 0 := by
    rintro rfl
    exact (by norm_num : ¬ (1 : ℝ) < 0) hw.1
  have heq : (fun w : ℂ => w⁻¹) '' strip = domain := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (inv_strip (inv_ne_zero (hnz hw))).mpr (by simpa only [inv_inv] using (show 1 < w.re ∧ w.re < 3 from hw))
    · intro hz
      exact ⟨z⁻¹, (inv_strip (nonzero hz)).mp hz, inv_inv z⟩
  rw [← heq]
  exact (hc.isConnected hn).image _ (continuousOn_id.inv₀ fun _ hw => hnz hw)

lemma domain_bounded : Bornology.IsBounded domain := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz => ?_⟩
  have h := hz.1
  have h' := Complex.re_le_norm z
  nlinarith [Complex.sq_norm z, sq_nonneg (‖z‖ - 1)]

lemma real_subset : MapsTo (fun r : ℝ => (r : ℂ)) (Ioo (1/3) 1) domain := by
  intro r ⟨hr, hr'⟩
  change normSq (r : ℂ) < _ ∧ _ < 3 * normSq (r : ℂ)
  rw [normSq_ofReal, ofReal_re]
  constructor <;> nlinarith [mul_pos (by linarith : 0 < r) (sub_pos.mpr hr'),
    mul_pos (by linarith : 0 < r) (sub_pos.mpr hr)]

lemma endpoints : (1 : ℂ) ∈ frontier domain ∧ ((1/3 : ℝ) : ℂ) ∈ frontier domain := by
  have hc := real_subset.closure continuous_ofReal
  rw [closure_Ioo (by norm_num : (1/3 : ℝ) ≠ 1)] at hc
  rw [domain_open.frontier_eq]
  constructor
  · refine ⟨?_, by norm_num [domain]⟩
    simpa using hc (show (1 : ℝ) ∈ Icc (1/3) 1 by constructor <;> norm_num)
  · refine ⟨hc (show (1/3 : ℝ) ∈ Icc (1/3) 1 by constructor <;> norm_num), ?_⟩
    norm_num [domain, normSq_ofReal]

/-- Away from the tangency the frontier has two pieces, distinguished by the sign of
    the real part minus twice the squared norm. A circle stays connected after a puncture. -/
lemma no_circle (e : Circle ≃ₜ ↥(frontier domain)) : False := by
  let f (c : Circle) : ℂ := (e c).val
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  let U := {c : Circle | f c ≠ 0}
  have hu : IsPreconnected U := by
    by_cases h : ∃ c, f c = 0
    · obtain ⟨c, hc⟩ := h
      have he : U = {c}ᶜ := by
        ext x
        change (f x ≠ 0) ↔ x ≠ c
        rw [← hc]
        exact not_congr hi.eq_iff
      rw [he]
      exact (Circle.isPathConnected_compl_singleton c).isConnected.isPreconnected
    · have he : U = univ := eq_univ_of_forall fun x hx => h ⟨x, hx⟩
      rw [he]
      exact isPreconnected_univ
  let g (c : Circle) := (f c).re - 2 * normSq (f c)
  have hg : Continuous g := (continuous_re.comp hf).sub
    (continuous_const.mul (continuous_normSq.comp hf))
  let a := e.symm ⟨1, endpoints.1⟩
  let b := e.symm ⟨((1/3 : ℝ) : ℂ), endpoints.2⟩
  have ha : f a = 1 := by simp [f, a]
  have hb : f b = ((1/3 : ℝ) : ℂ) := by simp [f, b]
  have hau : a ∈ U := (show f a ≠ 0 by rw [ha]; norm_num)
  have hbu : b ∈ U := (show f b ≠ 0 by rw [hb]; norm_num)
  obtain ⟨c, hcu, hc⟩ := hu.intermediate_value hau hbu hg.continuousOn
    (show (0:ℝ) ∈ Icc (g a) (g b) by constructor <;> norm_num [g, ha, hb, normSq_ofReal])
  have hpos := normSq_pos.mpr (show f c ≠ 0 from hcu)
  have hz : f c ∈ domain := by
    change (f c).re - 2 * normSq (f c) = 0 at hc
    exact ⟨by linarith, by linarith⟩
  have hfr : f c ∈ frontier domain := (e c).property
  rw [domain_open.frontier_eq] at hfr
  exact hfr.2 hz

end ShrinkingExample

namespace ShrinkingBounds
open Complex

/-- Dividing the strip coordinate by this polynomial pushes both boundary lines inward
    and sends both ends of the strip to the same limit. -/
noncomputable def quad (t : ℝ) (w : ℂ) : ℂ := 1 + 4 * (t : ℂ) - t * w^2

lemma strip_bound {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : |w.re| ≤ 1) :
    quad t w ≠ 0 ∧ |(w / quad t w).re| < 1 := by
  let x := w.re
  let y := w.im
  let q := quad t w
  have hxx : x^2 ≤ 1 := by
    have h := abs_le.mp hw
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith [h.2]) (show 0 ≤ 1 + x by linarith [h.1])]
  have hqr : q.re = 1 + 4*t - t * (x^2 - y^2) := by
    simp [q, quad, x, y, pow_two, Complex.mul_re]
  have hqi : q.im = -(2*t*x*y) := by
    simp [q, quad, x, y, pow_two, Complex.mul_im]
    ring
  have hl : 1 + 3*t + t*y^2 ≤ q.re := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hxx)]
  have hty : 0 ≤ t*y^2 := mul_nonneg ht.le (sq_nonneg _)
  have hpos : 0 < q.re := by linarith
  have hn : q ≠ 0 := by intro he; simp [he] at hpos
  refine ⟨hn, ?_⟩
  have hden : 1 + 5*t + t*y^2 < normSq q := by
    rw [normSq_apply]
    nlinarith [sq_nonneg (q.re - 1), sq_nonneg q.im]
  have hxabs : |x| ≤ 1 := hw
  have hterm : |1 + 4*t - t*(x^2 + y^2)| ≤ 1 + 5*t + t*y^2 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hxx), mul_nonneg ht.le (sq_nonneg x)]
  have hnum : w.re*q.re + w.im*q.im = x*(1 + 4*t - t*(x^2 + y^2)) := by
    change x*q.re + y*q.im = _
    rw [hqr, hqi]
    ring
  change |(w/q).re| < 1
  rw [div_re, ← add_div, hnum, abs_div, abs_of_pos (normSq_pos.mpr hn),
    div_lt_iff₀ (normSq_pos.mpr hn), one_mul, abs_mul]
  exact lt_of_le_of_lt (by
    calc |x| * |1 + 4*t - t*(x^2 + y^2)| ≤ 1 * _ := mul_le_mul_of_nonneg_right hxabs (abs_nonneg _)
         _ ≤ _ := by simpa using hterm) hden

end ShrinkingBounds

namespace ShrinkingExample
open Complex Set Filter ShrinkingBounds

noncomputable def numerator (t : ℝ) (z : ℂ) : ℂ := z^2 + 4*t*z - t
noncomputable def denominator (t : ℝ) (z : ℂ) : ℂ := (1 + 8*(t:ℂ))*z - 2*t
noncomputable def shrink (t : ℝ) (z : ℂ) : ℂ := numerator t z / denominator t z

/-- In the strip coordinate w = 1/z - 2, the new coordinate is w / quad t w.
    The rational expression for shrink also gives its value at the tangency z = 0. -/
lemma shrink_closed {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closure domain) :
    denominator t z ≠ 0 ∧ shrink t z ∈ domain := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  by_cases hn : z = 0
  · subst z
    have hd : denominator t 0 ≠ 0 := by simp [denominator, ht']
    refine ⟨hd, ?_⟩
    have hh : shrink t 0 = ((1/2 : ℝ):ℂ) := by
      simp [shrink, numerator, denominator]
      field_simp
    rw [hh]
    exact real_subset (show (1/2 : ℝ) ∈ Ioo (1/3) 1 by constructor <;> norm_num)
  let w : ℂ := z⁻¹ - 2
  let q : ℂ := quad t w
  have hw : |w.re| ≤ 1 := by
    have hpos := normSq_pos.mpr hn
    obtain ⟨h₁, h₂⟩ := weak_ineq hz
    have h₃ : 1 ≤ z.re / normSq z := (le_div_iff₀ hpos).2 (by simpa using h₁)
    have h₄ : z.re / normSq z ≤ 3 := (div_le_iff₀ hpos).2 h₂
    simp only [w, sub_re, inv_re, re_ofNat, abs_le]
    constructor <;> linarith
  obtain ⟨hq, hr⟩ := strip_bound ht hw
  change q ≠ 0 at hq
  change |(w / q).re| < 1 at hr
  have hstrip : 1 < (2 + w/q).re ∧ (2 + w/q).re < 3 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hr
    simp only [add_re, re_ofNat]
    constructor <;> linarith
  have hsum : 2 + w/q ≠ 0 := by
    intro he
    rw [he] at hstrip
    norm_num at hstrip
  have hnume : numerator t z = z^2*q := by
    dsimp [numerator, q, quad, w]
    field_simp [hn]
    ring
  have hden : denominator t z = z^2*q*(2 + w/q) := by
    calc denominator t z = z^2*(2*q + w) := by
           dsimp [denominator, q, quad, w]
           field_simp [hn]
           ring
         _ = _ := by field_simp [hq]
  have hprod : z^2*q ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) hq
  refine ⟨hden ▸ mul_ne_zero hprod hsum, ?_⟩
  have heq : shrink t z = (2 + w/q)⁻¹ := by
    rw [shrink, hnume, hden]
    field_simp [hprod, hsum]
  rw [heq]
  apply (inv_strip (inv_ne_zero hsum)).2
  simpa only [inv_inv] using hstrip

lemma shrink_cont {t : ℝ} (ht : 0 < t) : ContinuousOn (shrink t) (closure domain) := by
  apply ContinuousOn.div (f := numerator t) (g := denominator t)
  · unfold numerator
    fun_prop
  · unfold denominator
    fun_prop
  · exact fun z hz => (shrink_closed ht hz).1

lemma shrink_diff {t : ℝ} (ht : 0 < t) : DifferentiableOn ℂ (shrink t) domain := by
  apply DifferentiableOn.div (c := numerator t) (d := denominator t)
  · unfold numerator
    fun_prop
  · unfold denominator
    fun_prop
  · exact fun z hz => (shrink_closed ht (subset_closure hz)).1

lemma shrink_limit {z : ℂ} (hz : z ∈ domain) :
    Tendsto (fun k : ℕ => shrink (1/((k:ℝ)+1)) z) atTop (nhds z) := by
  have hn := nonzero hz
  have hd : denominator 0 z ≠ 0 := by simpa [denominator] using hn
  have hc : ContinuousAt (fun t : ℝ => shrink t z) 0 := by
    have hnum : ContinuousAt (fun t : ℝ => numerator t z) 0 := by
      unfold numerator
      fun_prop
    have hden : ContinuousAt (fun t : ℝ => denominator t z) 0 := by
      unfold denominator
      fun_prop
    exact hnum.div hden hd
  have hzero : shrink 0 z = z := by
    simp [shrink, numerator, denominator, pow_two, hn]
  have hlim : Tendsto (fun t : ℝ => shrink t z) (nhds 0) (nhds z) := by
    simpa only [hzero] using hc.tendsto
  exact hlim.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end ShrinkingExample

open ShrinkingExample in
theorem OMA.solution : type_of% @OMA.S_mo_368377.main := by
  intro h
  apply no_circle (Classical.choice ((h domain domain_open domain_connected domain_bounded).mp ?_))
  refine ⟨fun k => shrink (1/((k:ℝ)+1)), fun k => ?_, fun _ hz => shrink_limit hz⟩
  have ht : 0 < 1/((k:ℝ)+1) := by positivity
  exact ⟨shrink_cont ht, fun _ hz => (shrink_closed ht hz).2, shrink_diff ht⟩
