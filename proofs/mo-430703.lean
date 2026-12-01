import OMAStatements.S_mo_430703

/- Sam Forster's comment of 2022-09-18 specifies equal source and target dimensions.
The construction uses a sum of tents on successively finer grids. -/
namespace OMA.S_mo_430703
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section

private theorem holder_of_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {K r : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (K:ℝ) * dist x y ^ (r:ℝ)) :
    HolderOnWith K r f s := by
  intro x hx y hy
  have H := ENNReal.ofReal_le_ofReal (h x hx y hy)
  simpa only [edist_dist, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using H

private theorem ambient (d : ℕ) (s : Set (E d)) : dimH s ≤ d := by
  simpa [Real.dimH_univ_eq_finrank, E] using dimH_mono (subset_univ s)

private theorem obstruction (d : ℕ) (hd : 0 < d) (f : E d → E d) (hf : ContDiff ℝ 2 f) :
    dimH (f '' {x | fderiv ℝ f x = 0}) ≠ d := by
  let s := {x | fderiv ℝ f x = 0}
  have h : dimH (f '' s) ≤ dimH s / (2:ℝ≥0) := by
    apply dimH_image_le_of_locally_holder_on (by norm_num : (0:ℝ≥0)<2)
    intro x hx
    obtain ⟨K,t,ht,hK⟩ := (hf.fderiv_right (m:=1) (by norm_num)).contDiffAt
      (x:=x) |>.exists_lipschitzOnWith
    obtain ⟨r,hr,hrt⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨K, ball x r ∩ s, by simpa [inter_comm] using inter_mem_nhdsWithin s (ball_mem_nhds x hr), holder_of_dist ?_⟩
    intro a ha b hb
    let u := ball x r ∩ closedBall b (dist a b)
    have hcv : Convex ℝ u := (convex_ball _ _).inter (convex_closedBall _ _)
    have hnorm (z) (hz : z ∈ u) : ‖fderiv ℝ f z‖ ≤ K * dist a b := by
      have h0 : fderiv ℝ f b = 0 := hb.2
      have h1 := hK.dist_le_mul z (hrt hz.1) b (hrt hb.1)
      rw [h0,dist_zero_right] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hz.2 K.coe_nonneg)
    have H := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hf.differentiable (by norm_num)).differentiableAt (x:=z)) hnorm
      (show b ∈ u from ⟨hb.1, mem_closedBall_self dist_nonneg⟩)
      (show a ∈ u from ⟨ha.1, mem_closedBall.2 le_rfl⟩)
    simpa [dist_eq_norm, sq, mul_assoc] using H
  intro he
  change dimH (f '' s) = d at he
  rw [he] at h
  norm_num at h
  have h' : (d:ℝ≥0∞) ≤ (d:ℝ≥0∞)/2 := h.trans (by gcongr; exact ambient d s)
  have hh := ENNReal.toReal_mono (by finiteness) h'
  simp at hh
  exact (by exact_mod_cast hd : (0:ℝ)<d).not_ge (by linarith)

private def a (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2
private theorem apos (n : ℕ) : 0 < a n := by unfold a; positivity
private theorem asum : Summable a := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  unfold a
  simpa using h
private def D : ℝ := 16*(1+∑' n, a n)
private theorem Dge : 16 ≤ D := by
  unfold D; linarith [(show 0 ≤ ∑' n, a n from tsum_nonneg (fun n => (apos n).le))]
private theorem Dpos : 0<D := lt_of_lt_of_le (by norm_num) Dge
private def mesh (n : ℕ) := (1/2:ℝ)^n
private theorem mpos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
private theorem mesh_cancel (n : ℕ) : (2:ℝ)^n * mesh n = 1 := by
  simp [mesh]
private def rad (n : ℕ) := mesh n * a n / D
private theorem rpos (n : ℕ) : 0 < rad n := div_pos (mul_pos (mpos _) (apos _)) Dpos
private theorem rle (n : ℕ) : rad n ≤ mesh n := by
  apply (div_le_iff₀ Dpos).2
  apply mul_le_mul_of_nonneg_left _ (mpos _).le
  have : a n ≤ 1 := by
    unfold a; apply (div_le_iff₀ (by positivity)).2; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith [Dge]
private abbrev Grid (n : ℕ) := Fin (2^n+1)
private def grid (n : ℕ) (j : Grid n) : ℝ := (j.val:ℝ)*mesh n
private def holes (n : ℕ) : Set ℝ := ⋃ j : Grid n, ball (grid n j) (rad n)
private def good : Set ℝ := Icc 0 1 \ ⋃ n, holes n

private theorem hole_measure (n : ℕ) : volume (holes n) ≤ ENNReal.ofReal (4 * a n / D) := by
  calc
    _ ≤ _ := measure_iUnion_fintype_le volume _
    _ = ENNReal.ofReal (((2:ℝ)^n+1)*(2*rad n)) := by
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^n+1), ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [Real.volume_ball, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul,
        ENNReal.ofReal_pow]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h : (2:ℝ)^n+1 ≤ 2*2^n := by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)]
      calc
        _ ≤ (2*2^n)*(2*rad n) := mul_le_mul_of_nonneg_right h (by linarith [rpos n])
        _ = _ := by unfold rad; linear_combination (4*a n/D)*mesh_cancel n

private theorem good_vol : volume good ≠ 0 := by
  intro hz
  have hU : volume (⋃ n, holes n) ≤ ENNReal.ofReal (4*(∑' n, a n)/D) := by
    calc
      _ ≤ _ := measure_iUnion_le _
      _ ≤ _ := ENNReal.tsum_le_tsum (hole_measure)
      _ = _ := by
        have ha : Summable (fun n => 4*a n / D) := (asum.mul_left 4).div_const _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity [apos n,Dpos]) ha,
          tsum_div_const, tsum_mul_left]
  have hs : Icc (0:ℝ) 1 ⊆ good ∪ ⋃ n, holes n := by unfold good; grind
  have h := (measure_mono (μ:=volume) hs).trans (measure_union_le _ _)
  rw [hz, zero_add, Real.volume_Icc] at h
  have H := h.trans hU
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity [Dpos,(show 0 ≤ ∑' n, a n from tsum_nonneg (fun n => (apos n).le))] : 0 ≤ 4*(∑' n, a n)/D)] at H
  have ht := (show 0 ≤ ∑' n, a n from tsum_nonneg (fun n => (apos n).le))
  have := (le_div_iff₀ Dpos).1 H
  unfold D at this
  linarith

private def tent (n : ℕ) (x : ℝ) := a n * max 0 (1 - infDist x (range (grid n)) / rad n)
private theorem tent_nn (n : ℕ) (x : ℝ) : 0 ≤ tent n x := mul_nonneg (apos _).le (le_max_left ..)
private theorem tent_bound (n : ℕ) (x : ℝ) : ‖tent n x‖ ≤ a n := by
  rw [Real.norm_of_nonneg (tent_nn ..)]
  exact (mul_le_mul_of_nonneg_left (max_le (by norm_num : (0:ℝ)≤1)
    (sub_le_self _ (div_nonneg infDist_nonneg (rpos _).le))) (apos _).le).trans_eq (mul_one _)
private def g (x : ℝ) := ∑' n, tent n x
private theorem gcont : Continuous g := continuous_tsum
  (fun _ => continuous_const.mul (continuous_const.max (continuous_const.sub
    ((continuous_infDist_pt _).div_const _)))) asum tent_bound
private theorem gsum (x : ℝ) : Summable (fun n => tent n x) :=
  .of_norm_bounded asum (fun n => tent_bound n x)
private theorem gnn (x : ℝ) : 0 ≤ g x := tsum_nonneg (fun n => tent_nn n x)
private theorem gzero {x} (hx : x ∈ good) : g x = 0 := by
  unfold g
  convert (tsum_zero : (∑' _ : ℕ, (0:ℝ)) = 0) using 2
  funext n
  have hn : x ∉ holes n := fun h => hx.2 (mem_iUnion.2 ⟨n,h⟩)
  have hi : rad n ≤ infDist x (range (grid n)) := by
    apply (le_infDist (range_nonempty _)).2
    rintro _ ⟨j,rfl⟩
    exact not_lt.1 (fun h => hn (mem_iUnion.2 ⟨j,h⟩))
  have hh := (le_div_iff₀ (rpos n)).2 (by simpa using hi : 1*rad n ≤ _)
  simp [tent, max_eq_left (by linarith : 1-infDist x (range (grid n))/rad n ≤ 0)]
private def H (x : ℝ) := ∫ t in (0:ℝ)..x, g t
private theorem Hderiv (x : ℝ) : HasDerivAt H (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (gcont.intervalIntegrable _ _)
    gcont.stronglyMeasurable.stronglyMeasurableAtFilter gcont.continuousAt
private theorem Hsmooth : ContDiff ℝ 1 H :=
  contDiff_one_iff_deriv.2 ⟨fun x => (Hderiv x).differentiableAt,
    (show deriv H = g from funext fun x => (Hderiv x).deriv) ▸ gcont⟩

private theorem grid_lower {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    ∃ n, y-x ≤ 8*mesh n ∧ mesh n * a n ^ 2 / (2*D) ≤ H y - H x := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one
    (show 0 < (y-x)/4 by linarith) (by linarith) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  let n := k+1
  have hs : mesh n < (y-x)/4 := hk
  have h8 : y-x ≤ 8*mesh n := by
    change y-x ≤ 8*((1/2:ℝ)^(k+1)); rw [pow_succ]; linarith
  refine ⟨n,h8,?_⟩
  have hm := mpos n
  let v := (x+mesh n)/mesh n
  have hv : 0 ≤ v := div_nonneg (by linarith) hm.le
  have v_le : v ≤ (2:ℝ)^n := (div_le_iff₀ hm).2 (by rw [mesh_cancel]; linarith)
  have hj : ⌈v⌉₊ ≤ 2^n := Nat.ceil_le.2 (by exact_mod_cast v_le)
  let j : Grid n := ⟨⌈v⌉₊, by omega⟩
  let q := grid n j
  have qlow : x+mesh n ≤ q := (div_le_iff₀ hm).1 (Nat.le_ceil v)
  have qhigh : q ≤ x+2*mesh n := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hv) hm
    have hv' : v*mesh n = x+mesh n := div_mul_cancel₀ _ hm.ne'
    change (⌈v⌉₊:ℝ)*mesh n ≤ _
    linarith
  let l := q-rad n/2
  let u := q+rad n/2
  have hr := rpos n
  have hl : x ≤ l := by dsimp [l]; linarith [rle n]
  have hu : u ≤ y := by dsimp [u]; linarith [rle n]
  have hlu : l ≤ u := by dsimp [l,u]; linarith
  have hg (z) (hz : z ∈ Icc l u) : a n/2 ≤ g z := by
    have hz' : dist z q ≤ rad n/2 := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [show q-rad n/2 ≤ z from hz.1],by linarith [show z ≤ q+rad n/2 from hz.2]⟩
    have hi := (infDist_le_dist_of_mem (x:=z) (show q ∈ range (grid n) from ⟨j,rfl⟩)).trans hz'
    have hi' : infDist z (range (grid n))/rad n ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith)
    have ht : a n/2 ≤ tent n z := by
      have hc : 1/2 ≤ max 0 (1-infDist z (range (grid n))/rad n) :=
        le_trans (by linarith) (le_max_right _ _)
      simpa [tent, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc (apos n).le
    exact ht.trans ((gsum z).le_tsum n (fun i _ => tent_nn i z))
  have hin := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ : ℝ => a n/2) hlu intervalIntegrable_const
    (gcont.intervalIntegrable l u) hg
  have hall := intervalIntegral.integral_mono_interval hl hlu hu
    (μ:=volume) (f:=g) (ae_of_all _ (fun t => gnn t)) (gcont.intervalIntegrable x y)
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (gcont.intervalIntegrable 0 x)
    (gcont.intervalIntegrable x y)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hin
  change _ ≤ (∫ t in (0:ℝ)..y, g t) - ∫ t in (0:ℝ)..x, g t
  have calc0 : (u-l)*(a n/2) = mesh n * a n ^ 2 / (2*D) := by unfold u l rad; ring
  linarith

private theorem mesh_decay {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, mesh n ^ α ≤ B * a n ^ 2 := by
  let b := (1/2:ℝ)^α
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  obtain ⟨M,hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 4 hb.le hb1).bddAbove_range
  refine ⟨max 1 (M/b), lt_of_lt_of_le zero_lt_one (le_max_left ..),fun n => ?_⟩
  have hn := hM (mem_range_self (n+1))
  change ((↑(n+1:ℕ):ℝ)^4 * b^(n+1)) ≤ M at hn
  rw [Nat.cast_add_one,pow_succ b] at hn
  have hp : mesh n ^ α = b^n := by
    unfold mesh b
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),mul_comm]
  rw [hp,a,div_pow,one_pow,mul_one_div]
  apply (le_div_iff₀ (by positivity)).2
  apply le_trans _ (le_max_right ..)
  apply (le_div_iff₀ hb).2
  nlinarith only [hn]

private theorem Hpower {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist x y ^ p ≤ C * dist (H x) (H y) := by
  obtain ⟨B,hB,hbn⟩ := mesh_decay (sub_pos.mpr hp)
  let C := (8:ℝ)^p * B * (2*D)
  have hC : 0 < C := by dsimp [C]; positivity [Dpos]
  refine ⟨C,hC,?_⟩
  suffices h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x < y →
      dist x y ^ p ≤ C * dist (H x) (H y) by
    intro x hx y hy
    rcases lt_trichotomy x y with h'|rfl|h'
    · exact h x hx y hy h'
    · simp [Real.zero_rpow (by linarith : p≠0)]
    · simpa [dist_comm] using h y hy x hx h'
  intro x hx y hy hxy
  obtain ⟨n,h8,hn⟩ := grid_lower hx.1 hy.2 hxy
  have hm := mpos n
  have hyx : 0 ≤ H y-H x := le_trans (by positivity [apos n,Dpos]) hn
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy.le),
    Real.dist_eq,abs_sub_comm (H x),abs_of_nonneg hyx]
  calc
    (y-x)^p ≤ (8*mesh n)^p := Real.rpow_le_rpow (by linarith) h8 (by linarith)
    _ = (8:ℝ)^p * (mesh n * mesh n^(p-1)) := by
      rw [Real.mul_rpow (by norm_num) hm.le, mul_comm (mesh n), ← Real.rpow_add_one hm.ne']; ring_nf
    _ ≤ (8:ℝ)^p * (mesh n * (B * a n^2)) := by gcongr; exact hbn n
    _ ≤ C * (H y-H x) := by
      have hmul := (div_le_iff₀ (by positivity [Dpos])).1 hn
      dsimp [C]; calc
        _ = (8:ℝ)^p * B * (mesh n * a n^2) := by ring
        _ ≤ (8:ℝ)^p * B * ((H y-H x)*(2*D)) := by gcongr
        _ = _ := by ring

private def S (d : ℕ) : Set (Fin d → ℝ) := Set.pi univ (fun _ => good)
private def F (d : ℕ) (x : Fin d → ℝ) (i : Fin d) := H (x i)
private theorem S_dim (d : ℕ) : (d:ℝ≥0∞) ≤ dimH (S d) := by
  have hv : volume (S d) ≠ 0 := by
    rw [S,volume_pi_pi]; simp [good_vol]
  have hμ := hausdorffMeasure_pi_real (ι:=Fin d)
  simp only [Fintype.card_fin] at hμ
  have H' := le_dimH_of_hausdorffMeasure_ne_zero (d:=(d:ℝ≥0)) (s:=S d)
  exact_mod_cast H' (by simpa [hμ] using hv)

private theorem Fsmooth (d : ℕ) : ContDiff ℝ 1 (F d) :=
  contDiff_pi.2 (fun i => Hsmooth.comp (contDiff_apply ℝ ℝ i))

private theorem Fderiv {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ S d) :
    HasFDerivAt (F d) (0 : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x := by
  apply hasFDerivAt_pi''
  intro i
  have hz := Hderiv (x i)
  rw [gzero (hx i (mem_univ i))] at hz
  have h0 : HasFDerivAt H (0 : ℝ →L[ℝ] ℝ) (x i) := by simpa using hz.hasFDerivAt
  simpa [F,Function.comp_def] using h0.comp x (hasFDerivAt_apply (𝕜:=ℝ) i x)

private theorem Fdist (d : ℕ) {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ K : ℝ≥0, ∀ x ∈ S d, ∀ y ∈ S d, dist x y ≤ K * dist (F d x) (F d y)^r := by
  obtain ⟨C,hC,h⟩ := Hpower ((one_lt_inv₀ hr).2 hr1)
  refine ⟨⟨C^r,Real.rpow_nonneg hC.le _⟩,fun x hx y hy => ?_⟩
  apply (dist_pi_le_iff (mul_nonneg (Real.rpow_nonneg hC.le r) (Real.rpow_nonneg dist_nonneg r))).2
  intro i
  have hxi : x i ∈ good := hx i (mem_univ i)
  have hyi : y i ∈ good := hy i (mem_univ i)
  have H1 := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _)
    (h (x i) hxi.1 (y i) hyi.1) hr.le
  rw [Real.rpow_inv_rpow dist_nonneg hr.ne',Real.mul_rpow hC.le dist_nonneg] at H1
  exact H1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (dist_le_pi_dist (F d x) (F d y) i) hr.le)
    (Real.rpow_nonneg hC.le _))

private theorem Fdim (d : ℕ) : (d:ℝ≥0∞) ≤ dimH (F d '' S d) := by
  have hinj : InjOn (F d) (S d) := by
    obtain ⟨K,hK⟩ := Fdist d (by norm_num : (0:ℝ)<1/2) (by norm_num)
    intro x hx y hy he
    have h := hK x hx y hy
    rw [he,dist_self, Real.zero_rpow (by norm_num),mul_zero] at h
    exact dist_le_zero.1 h
  have hb (r : ℝ≥0) (hr : 0<r) (hr1 : r<1) : (d:ℝ) * r ≤ (dimH (F d '' S d)).toReal := by
    obtain ⟨K,hK⟩ := Fdist d (r:=(r:ℝ)) hr hr1
    have hh : HolderOnWith K r (Function.invFunOn (F d) (S d)) (F d '' S d) := by
      apply holder_of_dist
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [hinj.leftInvOn_invFunOn hx,hinj.leftInvOn_invFunOn hy]
      exact hK x hx y hy
    have hdim := hh.dimH_image_le hr
    rw [hinj.invFunOn_image Subset.rfl] at hdim
    have hdiv := (S_dim d).trans hdim
    have hh' := (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hr.ne')) (Or.inl ENNReal.coe_ne_top)).1 hdiv
    simpa using ENNReal.toReal_mono (Real.dimH_ne_top _) hh'
  apply (ENNReal.toReal_le_toReal (by simp) (Real.dimH_ne_top _)).1
  simp only [ENNReal.toReal_natCast]
  by_contra! hc
  let t := (dimH (F d '' S d)).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hd : 0 < (d:ℝ) := ht.trans_lt hc
  obtain ⟨r,hr,hr1⟩ := exists_between ((div_lt_one hd).2 hc)
  have hr0 : 0<r := (div_nonneg ht hd.le).trans_lt hr
  have H1 := hb ⟨r,hr0.le⟩ hr0 hr1
  change (d:ℝ)*r ≤ t at H1
  have H2 := (div_lt_iff₀ hd).1 hr
  linarith [mul_comm r (d:ℝ)]

private theorem example_map (d : ℕ) : ∃ f : E d → E d, ContDiff ℝ 1 f ∧
    dimH (f '' {x | fderiv ℝ f x = 0}) = d := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let f : E d → E d := e.symm ∘ F d ∘ e
  refine ⟨f,e.symm.contDiff.comp ((Fsmooth d).comp e.contDiff),le_antisymm (ambient _ _) ?_⟩
  have hs : e.symm '' (F d '' S d) ⊆ f '' {x | fderiv ℝ f x = 0} := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨e.symm x,?_,by simp [f]⟩
    have h0 : HasFDerivAt (𝕜:=ℝ) (F d) 0 (e (e.symm x)) := by simpa using Fderiv hx
    have h := (e.symm.hasFDerivAt (x:=F d (e (e.symm x)))).comp (e.symm x)
      (h0.comp (e.symm x) e.hasFDerivAt)
    simpa [f] using h.fderiv
  exact (Fdim d).trans ((e.symm.dimH_image _).ge.trans (dimH_mono hs))

end
end OMA.S_mo_430703

open OMA.S_mo_430703 in
theorem OMA.solution : type_of% @OMA.S_mo_430703.main := by
  intro d
  refine ⟨example_map d,?_⟩
  rintro hd ⟨f,hf,hfd⟩
  exact obstruction d hd f hf hfd
