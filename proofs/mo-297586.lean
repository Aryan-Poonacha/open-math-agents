import OMAStatements.S_mo_297586

namespace WeightedBall
open OMA.S_mo_297586 Metric MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {n : ℕ}

theorem extension {f : (Space n) → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 1)) :
    ∃ g : (Space n) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x ∈ ball (0 : (Space n)) (3/4), g =ᶠ[𝓝 x] f := by
  let b : ContDiffBump (0 : (Space n)) := ⟨3/4, 7/8, by norm_num, by norm_num⟩
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro x
    by_cases hx : x ∈ ball (0 : (Space n)) 1
    · exact b.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
    · have h : x ∉ tsupport (b : (Space n) → ℝ) := by
        rw [b.tsupport_eq]
        simp only [mem_closedBall, dist_zero_right, mem_ball, not_lt] at hx ⊢
        change ¬ ‖x‖ ≤ 7/8
        linarith
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
    change b y = 1 at hy
    simp [hy]

theorem lap_congr {f g : (Space n) → ℝ} {x : (Space n)} (h : f =ᶠ[𝓝 x] g) : lap f x = lap g x := by
  apply Finset.sum_congr rfl
  intro i _
  have hp : partialD i f =ᶠ[𝓝 x] partialD i g := h.fderiv.mono fun y hy =>
    congrArg (fun D : (Space n) →L[ℝ] ℝ => D (EuclideanSpace.basisFun (Fin n) ℝ i)) hy
  exact congrArg (fun D : (Space n) →L[ℝ] ℝ => D (EuclideanSpace.basisFun (Fin n) ℝ i)) hp.fderiv_eq

noncomputable def w (k : ℕ) (z : (Space n)) : ℝ := (max (1/16-‖z‖^2) 0)^(k+1)

theorem w_nonneg (k : ℕ) (z : (Space n)) : 0 ≤ w k z := pow_nonneg (le_max_right _ _) _

theorem w_cont (k : ℕ) : Continuous (w (n := n) k) := by unfold w; fun_prop

theorem w_zero (k : ℕ) {z : (Space n)} (hz : 1/4 ≤ ‖z‖) : w k z = 0 := by
  have h : 1/16-‖z‖^2 ≤ 0 := by nlinarith [sq_nonneg (‖z‖-1/4)]
  simp only [w, max_eq_right h, zero_pow (Nat.succ_ne_zero k)]

theorem w_cpt (k : ℕ) : HasCompactSupport (w (n := n) k) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : (Space n)) (1/4))
  intro x hx
  apply w_zero
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

theorem weighted_int (k : ℕ) {F : (Space n) → ℝ} (h : Continuous F) :
    Integrable (fun z => w k z * F z) := ( (w_cont k).mul h).integrable_of_hasCompactSupport
      (w_cpt k).mul_right

theorem posPow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (max u 0)^(k+2)) (((k:ℝ)+2)*(max s 0)^(k+1)) s := by
  have hpos (u : ℝ) : HasDerivAt (fun y : ℝ => y^(k+2)) (((k:ℝ)+2)*u^(k+1)) u := by
    simpa using hasDerivAt_pow (k+2) u
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le]; simp only [pow_succ, mul_zero]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with u hu
    simp [max_eq_right hu.le]
  · simp only [max_self, zero_pow (Nat.succ_ne_zero k), mul_zero]
    have hp : HasDerivWithinAt (fun u : ℝ => (max u 0)^(k+2)) 0 (Ici 0) 0 := by
      have h := (hpos 0).hasDerivWithinAt (s := Ici 0)
      simp only [zero_pow (Nat.succ_ne_zero k), mul_zero] at h
      exact h.congr (fun u hu => by simp [max_eq_left (mem_Ici.mp hu)]) (by simp)
    have hm : HasDerivWithinAt (fun u : ℝ => (max u 0)^(k+2)) 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const 0 (Iic 0) (0:ℝ)).congr
      · intro u hu; simp [max_eq_right (mem_Iic.mp hu)]
      · simp
    have h := hm.union hp
    simpa using h
  · rw [max_eq_left hs.le]
    apply (hpos s).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with u hu
    simp [max_eq_left hu.le]

theorem w_diff (k : ℕ) (z : (Space n)) :
    HasFDerivAt (w (k+1))
      ((((k:ℝ)+2)*(max (1/16-‖z‖^2) 0)^(k+1)) • ((0 : (Space n) →L[ℝ] ℝ) - (2:ℕ) • innerSL ℝ z)) z := by
  exact (posPow k _).comp_hasFDerivAt z
    ((hasFDerivAt_const (1/16 : ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt)

theorem w_partial (k : ℕ) (i : Fin n) (z : (Space n)) :
    partialD i (w (k+1)) z = -2*((k:ℝ)+2)*z i*w k z := by
  unfold partialD
  rw [(w_diff k z).fderiv]
  simp [w, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  ring

theorem pd_smooth {g : (Space n) → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin n) : ContDiff ℝ ∞ (partialD i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

noncomputable def A (k : ℕ) (x : (Space n)) (g : (Space n) → ℝ) (t : ℝ) := ∫ z, w k z * g (x+t•z)

theorem derivA (k : ℕ) (x : (Space n)) {g : (Space n) → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (t : ℝ) : HasDerivAt (A k x g) (∫ z, w k z * fderiv ℝ g (x+t•z) z) t := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  have hcomp (s : ℝ) : Continuous (fun z : (Space n) => x+s•z) := by fun_prop
  have hF (s : ℝ) := (w_cont (n := n) k).mul (hg.continuous.comp (hcomp s))
  have hF' (s : ℝ) := (w_cont (n := n) k).mul ((hd.comp (hcomp s)).clm_apply continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := univ) (F := fun s z => w k z * g (x+s•z))
    (F' := fun s z => w k z * fderiv ℝ g (x+s•z) z)
    (bound := fun z => w k z * (C*‖z‖)) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (w_cpt k).mul_right)
    (hF' t).aestronglyMeasurable ?_ (weighted_int k (continuous_const.mul continuous_norm)) ?_).2
  · apply ae_of_all; intro z s _
    rw [norm_mul, Real.norm_eq_abs (w k z), abs_of_nonneg (w_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ g (x+s•z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg z))) (w_nonneg _ _)
  · apply ae_of_all; intro z s _
    have hz : HasDerivAt (fun r : ℝ => x+r•z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add x
    exact (((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hz).const_mul (w k z))

theorem coord_ibp (k : ℕ) (x : (Space n)) {g : (Space n) → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) (i : Fin n) :
    (∫ z, w k z * (z i * partialD i g (x+t•z))) =
    t/(2*((k:ℝ)+2)) * ∫ z, w (k+1) z * partialD i (partialD i g) (x+t•z) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  let P := fun z : (Space n) => partialD i g (x+t•z)
  let Q := fun z : (Space n) => partialD i (partialD i g) (x+t•z)
  have ha : Continuous (fun z : (Space n) => x+t•z) := by fun_prop
  have hP : Continuous P := (pd_smooth hg i).continuous.comp ha
  have hQ : Continuous Q := (pd_smooth (pd_smooth hg i) i).continuous.comp ha
  have ha' (z : (Space n)) : HasFDerivAt (fun y : (Space n) => x+t•y) (t • ContinuousLinearMap.id ℝ (Space n)) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  have hp (z : (Space n)) := (((pd_smooth hg i).differentiable (by simp) (x+t•z)).hasFDerivAt).comp z (ha' z)
  have hp' (z : (Space n)) : fderiv ℝ P z e = t * Q z := by
    change fderiv ℝ ((partialD i g) ∘ (fun y : (Space n) => x+t•y)) z e = _
    rw [(hp z).fderiv]
    simp [Q, partialD, e]
  have hw' (z : (Space n)) : fderiv ℝ (w (k+1)) z e = -2*((k:ℝ)+2)*z i*w k z :=
    w_partial k i z
  have hz : Continuous (fun z : (Space n) => z i) := (EuclideanSpace.proj i).continuous
  have hL : Integrable (fun z : (Space n) => w k z * (z i * P z)) := weighted_int k (hz.mul hP)
  have hR := weighted_int (k+1) hQ
  have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := w (k+1)) (g := P) (v := e) (by
      simpa only [hw', show ∀ z : (Space n), (-2*((k:ℝ)+2)*z i*w k z)*P z =
          (-2*((k:ℝ)+2))*(w k z*(z i*P z)) by intro; ring] using hL.const_mul (-2*((k:ℝ)+2)))
    (by simpa only [hp', mul_left_comm (w (k+1) _) t] using hR.const_mul t)
    (weighted_int (k+1) hP) (fun z _ => (w_diff k z).differentiableAt)
    (fun z _ => (hp z).differentiableAt)
  simp_rw [hp', hw', show ∀ z : (Space n), w (k+1) z*(t*Q z) = t*(w (k+1) z*Q z) by intro; ring,
    show ∀ z : (Space n), (-2*((k:ℝ)+2)*z i*w k z)*P z =
      (-2*((k:ℝ)+2))*(w k z*(z i*P z)) by intro; ring] at ib
  rw [integral_const_mul, integral_const_mul] at ib
  change (∫ z, w k z * (z i * P z)) = _ * ∫ z, w (k+1) z * Q z
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2*((k:ℝ)+2) ≠ 0)]
  linear_combination -ib

theorem mean_deriv (k : ℕ) (x : (Space n)) {g : (Space n) → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (t : ℝ) : HasDerivAt (A k x g) (t/(2*((k:ℝ)+2)) * ∫ z, w (k+1) z * lap g (x+t•z)) t := by
  convert derivA k x hg hc t using 1
  have hDir (z : (Space n)) : fderiv ℝ g (x+t•z) z = ∑ i, z i * partialD i g (x+t•z) := by
    conv_lhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul, partialD]
  simp_rw [hDir, lap, Finset.mul_sum]
  have ha : Continuous (fun z : (Space n) => x+t•z) := by fun_prop
  rw [integral_finsetSum Finset.univ (f := fun (i : Fin n) (z : (Space n)) => w (k+1) z * partialD i (partialD i g) (x+t•z)) (fun i _ => weighted_int (k+1)
      ((pd_smooth (pd_smooth hg i) i).continuous.comp ha)),
    integral_finsetSum Finset.univ (f := fun (i : Fin n) (z : (Space n)) => w k z * (z i * partialD i g (x+t•z))) (fun i _ => weighted_int k ((EuclideanSpace.proj i).continuous.mul
      ((pd_smooth hg i).continuous.comp ha))), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (coord_ibp k x hg t i).symm

theorem inside {x z : (Space n)} {t : ℝ} (hx : x ∈ ball 0 (1/2)) (hz : ‖z‖ < 1/4) (ht : t ∈ Icc 0 1) :
    x+t•z ∈ ball 0 (3/4) := by
  rw [mem_ball, dist_zero_right] at hx ⊢
  have := norm_add_le x (t•z)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
  have htz := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
  linarith

theorem A_zero (k : ℕ) (x : (Space n)) (g : (Space n) → ℝ) :
    A k x g 0 = (∫ z : (Space n), w k z)*g x := by simp [A, integral_mul_const]

theorem mass_pos (k : ℕ) : 0 < ∫ z : (Space n), w k z := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0:(Space n))) (w_cont k)
    ((w_cont k).integrable_of_hasCompactSupport (w_cpt k)) (w_nonneg k)
  simp [w]

theorem lower_est {x : (Space n)} (hx : x ∈ ball (0 : (Space n)) (1/2)) {g : (Space n) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {l : ℝ} (hl : 0 < l)
    (hn : ∀ y ∈ ball 0 (3/4), 0 ≤ g y)
    (hL : ∀ y ∈ ball 0 (3/4), l*g y ≤ lap g y) :
    l*(∫ z : (Space n), w 1 z)*g x/8 ≤ A 0 x g 1 := by
  have ha (t : ℝ) : Continuous (fun z : (Space n) => x+t•z) := by fun_prop
  have hLap : Continuous (lap g) := continuous_finsetSum _ fun i _ =>
    (pd_smooth (pd_smooth hg i) i).continuous
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) :
      l*A k x g t ≤ ∫ z, w k z * lap g (x+t•z) := by
    rw [A, ←integral_const_mul]
    apply integral_mono ((weighted_int k (hg.continuous.comp (ha t))).const_mul l)
      (weighted_int k (hLap.comp (ha t)))
    intro z
    by_cases hz : ‖z‖ < 1/4
    · change l*(w k z*g (x+t•z)) ≤ w k z*lap g (x+t•z)
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hL _ (inside hx hz ht)) (w_nonneg _ _)
    · simp [w_zero k (le_of_not_gt hz)]
  have hnon (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ A k x g t := by
    apply integral_nonneg; intro z
    by_cases hz : ‖z‖ < 1/4
    · exact mul_nonneg (w_nonneg _ _) (hn _ (inside hx hz ht))
    · simp [w_zero k (le_of_not_gt hz)]
  have hm : MonotoneOn (A 1 x g) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      ((continuous_iff_continuousAt.mpr fun t => (mean_deriv 1 x hg hc t).continuousAt).continuousOn)
      (fun t _ => (mean_deriv 1 x hg hc t).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonneg (div_nonneg ht'.1 (by positivity))
      ((mul_nonneg hl.le (hnon 2 t ht')).trans (hbound 2 t ht'))
  let c := l*(∫ z : (Space n), w 1 z)*g x/8
  have hd (t : ℝ) := (mean_deriv 0 x hg hc t).sub ((hasDerivAt_pow 2 t).const_mul c)
  have hm' : MonotoneOn (fun t => A 0 x g t - c*t^2) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have hb := hbound 1 t ht'
    have hz := hm (left_mem_Icc.mpr zero_le_one) ht' ht'.1
    rw [A_zero] at hz
    have hh := mul_le_mul_of_nonneg_left (show l*((∫ z : (Space n), w 1 z)*g x) ≤
      ∫ z, w 1 z * lap g (x+t•z) from (mul_le_mul_of_nonneg_left hz hl.le).trans hb) ht'.1
    dsimp [c]
    norm_num at *
    linarith
  have hf := hm' (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hz := hnon 0 0 (left_mem_Icc.mpr zero_le_one)
  simp only [zero_pow (by decide : 2≠0), mul_zero, sub_zero, one_pow, mul_one] at hf
  exact show c ≤ _ by linarith

theorem upper_est {x : (Space n)} (hx : x ∈ ball 0 (1/2)) {f g : (Space n) → ℝ}
    (hg : Continuous g) (he : ∀ y ∈ ball 0 (3/4), g =ᶠ[𝓝 y] f)
    (hn : ∀ y ∈ ball 0 1, 0 ≤ f y)
    (h₂ : IntegrableOn (fun y => |f y|^2) (ball 0 1))
    (hb : (∫ y in ball 0 1, |f y|^2) ≤ 1) :
    A 0 x g 1 ≤ volume.real (ball (0 : (Space n)) 1)+1 := by
  let B := ball (0 : (Space n)) 1
  let H := B.indicator (fun y => 1+|f y|^2)
  have h1 : IntegrableOn (fun _ : (Space n) => (1 : ℝ)) B := integrableOn_const measure_ball_lt_top.ne
  have hH : Integrable H := (integrable_indicator_iff measurableSet_ball).mpr (h1.add h₂)
  have hle : A 0 x g 1 ≤ ∫ z, H (x+z) := by
    simp only [A, one_smul]
    apply integral_mono (weighted_int 0 (hg.comp (continuous_const.add continuous_id))) (hH.comp_add_left x)
    intro z
    change w 0 z * g (x+z) ≤ H (x+z)
    by_cases hz : ‖z‖ < 1/4
    · have hs : x+z ∈ ball 0 (3/4) := by simpa using inside hx hz (right_mem_Icc.mpr zero_le_one)
      have hB : x+z ∈ B := ball_subset_ball (by norm_num : (3:ℝ)/4 ≤ 1) hs
      change _ ≤ B.indicator _ _
      rw [indicator_of_mem hB, (he _ hs).eq_of_nhds]
      have hpos := hn _ hB
      have hw : w 0 z ≤ 1 := by
        simp only [w, Nat.zero_add, pow_one, max_le_iff]
        constructor <;> nlinarith [sq_nonneg ‖z‖]
      calc
        _ ≤ 1*f (x+z) := mul_le_mul_of_nonneg_right hw hpos
        _ ≤ _ := by rw [abs_of_nonneg hpos]; nlinarith [sq_nonneg (f (x+z)-1/2)]
    · rw [w_zero 0 (le_of_not_gt hz), zero_mul]
      exact indicator_nonneg (fun y _ => by positivity : ∀ y ∈ B, 0 ≤ 1+|f y|^2) _
  rw [integral_add_left_eq_self] at hle
  apply hle.trans
  change (∫ y, B.indicator (fun y => 1+|f y|^2) y) ≤ _
  rw [integral_indicator measurableSet_ball, integral_add h1 h₂, setIntegral_const]
  simpa [B] using add_le_add_left hb (volume.real B)

end WeightedBall

open WeightedBall OMA.S_mo_297586 Metric Filter Set MeasureTheory
open scoped Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_297586.main := by
  intro n f hs hn h₂ hL
  let m := ∫ z : Space n, w 1 z
  have hm : 0 < m := mass_pos 1
  let C := 8*(volume.real (ball (0 : Space n) 1)+1)/m
  apply squeeze_zero' (Eventually.of_forall (fun l =>
    Real.sSup_nonneg (by rintro _ ⟨x,_,rfl⟩; exact abs_nonneg _))) (g := fun l => C/l)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
    apply csSup_le ((nonempty_ball.mpr (by norm_num : (0:ℝ)<1/2)).image _)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg,hc,he⟩ := extension (hs l hl)
    have sub := ball_subset_ball (x := (0:Space n)) (by norm_num : (3:ℝ)/4 ≤ 1)
    have hn' (y) (hy : y ∈ ball (0:Space n) (3/4)) : 0 ≤ g y :=
      (he y hy).eq_of_nhds ▸ hn l hl y (sub hy)
    have hd' (y) (hy : y ∈ ball (0:Space n) (3/4)) : l*g y ≤ lap g y := by
      rw [(he y hy).eq_of_nhds, lap_congr (he y hy)]
      exact hL l hl y (sub hy)
    have lo := lower_est hx hg hc hl hn' hd'
    have hi := upper_est hx hg.continuous he (hn l hl) (h₂ l hl).1 (h₂ l hl).2
    have hxm := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 3/4) hx
    rw [(he x hxm).eq_of_nhds] at lo
    change |f l x| ≤ C/l
    rw [abs_of_nonneg (hn l hl x (sub hxm)), le_div_iff₀ hl]
    change _ ≤ _ / m
    rw [le_div_iff₀ hm]
    change l*m*f l x/8 ≤ _ at lo
    linarith only [lo.trans hi]
  · simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0)))
