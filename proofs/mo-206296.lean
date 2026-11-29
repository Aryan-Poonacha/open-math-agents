import OMAStatements.S_mo_206296

open Set Filter Metric
open scoped Topology ContDiff

namespace SlitDomain
abbrev Pt := Fin 2 → ℝ

def rect (a b c d : ℝ) : Set Pt :=
  (fun z : Pt => z 0) ⁻¹' Ioo a b ∩ (fun z : Pt => z 1) ⁻¹' Ioo c d
def dom : Set Pt := (rect (-2) 2 0 2 ∪ rect 1 2 (-2) 2) ∪ rect (-2) 2 (-2) 0

lemma rect_open (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

lemma rect_conn (a b c d : ℝ) : IsPreconnected (rect a b c d) :=
  ((convex_Ioo a b).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) |>.inter
    ((convex_Ioo c d).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))).isPreconnected

lemma dom_open : IsOpen dom := ((rect_open ..).union (rect_open ..)).union (rect_open ..)
lemma dom_conn : IsPreconnected dom := by
  apply IsPreconnected.union' _ _ (rect_conn _ _ _ _)
  · exact ⟨![3/2, -1], Or.inr (by norm_num [rect]), by norm_num [rect]⟩
  · exact IsPreconnected.union' ⟨![3/2,1], by norm_num [rect], by norm_num [rect]⟩ (rect_conn _ _ _ _) (rect_conn _ _ _ _)

lemma dom_bdd : Bornology.IsBounded dom := by
  apply (isBounded_closedBall (x := (0 : Pt)) (r := 2)).subset
  intro z hz
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rcases hz with (h|h)|h <;>
    rcases h with ⟨⟨h0,h0'⟩,⟨h1,h1'⟩⟩ <;> fin_cases i <;> rw [Real.norm_eq_abs, abs_le] <;>
    constructor <;> dsimp at * <;> linarith

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
noncomputable def g (t : ℝ) := t * bump t
noncomputable def prodXY (b c : ℝ → ℝ) (z : Pt) := b (z 0) * c (z 1)
noncomputable def u (z : Pt) := bump (z 0) * g (max (z 1) 0)
noncomputable def L (z : Pt) :=
  deriv (deriv (fun t => bump t)) (z 0) * g (max (z 1) 0) +
  bump (z 0) * deriv (deriv g) (max (z 1) 0)

lemma g_smooth : ContDiff ℝ 2 g := contDiff_id.mul bump.contDiff

lemma u_cont : Continuous u := (bump.contDiff (n := 2)).continuous.comp (continuous_apply 0) |>.mul
  (g_smooth.continuous.comp ((continuous_apply 1).max continuous_const))

lemma L_cont : Continuous L := by
  have hb : ContDiff ℝ 2 (fun t => bump t) := bump.contDiff
  have hg : ContDiff ℝ 2 g := g_smooth
  exact (((hb.deriv' (n := 1)).deriv' (n := 0)).continuous.comp (continuous_apply 0) |>.mul
    (hg.continuous.comp ((continuous_apply 1).max continuous_const))).add
    ((hb.continuous.comp (continuous_apply 0)).mul
      (((hg.deriv' (n := 1)).deriv' (n := 0)).continuous.comp ((continuous_apply 1).max continuous_const)))

lemma bump_zero_near {t : ℝ} (ht : 1/2 < |t|) : (fun x => bump x) =ᶠ[𝓝 t] (fun _ => 0) := by
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with x hx
  exact bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hx.le)

lemma g_id_near : g =ᶠ[𝓝 (0 : ℝ)] id := by
  filter_upwards [bump.eventuallyEq_one] with t ht
  simp [g, ht]

lemma g_zero : g 0 = 0 := by simp [g]

lemma g_second_zero : deriv (deriv g) 0 = 0 := by
  simpa using g_id_near.deriv.deriv_eq

lemma outside_dom {z : Pt} (hz : z ∉ dom) : u z = 0 ∧ L z = 0 := by
  by_cases hx : 1/2 < |z 0|
  · have h := bump_zero_near hx
    have hd := h.deriv.deriv_eq
    simp [u, L, h.eq_of_nhds, hd]
  by_cases hy : z 1 ≤ 0
  · simp [u, L, max_eq_right hy, g_zero, g_second_zero]
  have ht : 1/2 < |z 1| := by
    by_contra! h
    have hdom : z ∈ rect (-2) 2 0 2 := by
      have hs := abs_le.mp (le_of_not_gt hx)
      have hs' := abs_le.mp h
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact hz (Or.inl (Or.inl hdom))
  have he : g =ᶠ[𝓝 (z 1)] (fun _ => 0) := by
    filter_upwards [bump_zero_near ht] with t h using by simp [g,h]
  simp [u,L, max_eq_left (le_of_not_ge hy), he.eq_of_nhds, he.deriv.deriv_eq]

end SlitDomain

namespace SlitDomain

noncomputable def partialAt (f : Pt → ℝ) (i : Fin 2) (z : Pt) := fderiv ℝ f z (Pi.single i 1)
noncomputable def lap (f : Pt → ℝ) (z : Pt) := ∑ i, partialAt (partialAt f i) i z

lemma partial_prod (b c : ℝ → ℝ) (hb : Differentiable ℝ b) (hc : Differentiable ℝ c) :
    partialAt (prodXY b c) 0 = prodXY (deriv b) c ∧
    partialAt (prodXY b c) 1 = prodXY b (deriv c) := by
  have hd (z : Pt) := (((hb (z 0)).hasDerivAt.comp_hasFDerivAt (f := fun w : Pt => w 0) (f' := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z (hasFDerivAt_apply (𝕜 := ℝ) 0 z)).mul
    ((hc (z 1)).hasDerivAt.comp_hasFDerivAt (f := fun w : Pt => w 1) (f' := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z (hasFDerivAt_apply (𝕜 := ℝ) 1 z))).fderiv
  constructor <;> funext z <;> unfold partialAt prodXY <;>
    rw [show (fun z : Pt => b (z 0) * c (z 1)) = (b ∘ (fun z : Pt => z 0)) * (c ∘ (fun z : Pt => z 1)) from rfl, hd] <;>
    simp [mul_comm]

lemma lap_prod (b c : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) (z : Pt) :
    lap (prodXY b c) z = deriv (deriv b) (z 0) * c (z 1) + b (z 0) * deriv (deriv c) (z 1) := by
  have hb' := hb.differentiable (by norm_num)
  have hc' := hc.differentiable (by norm_num)
  rw [lap, Fin.sum_univ_two, (partial_prod b c hb' hc').1, (partial_prod b c hb' hc').2,
    (partial_prod _ _ hb.differentiable_deriv_two hc').1, (partial_prod _ _ hb' hc.differentiable_deriv_two).2]
  rfl

lemma lap_local {f h : Pt → ℝ} {z : Pt} (he : f =ᶠ[𝓝 z] h) : lap f z = lap h z := by
  apply Finset.sum_congr rfl
  intro i _
  have hp : partialAt f i =ᶠ[𝓝 z] partialAt h i :=
    (he.fderiv (𝕜 := ℝ)).fun_comp (fun ℓ => ℓ (Pi.single i 1))
  exact congrArg (fun ℓ : Pt →L[ℝ] ℝ => ℓ (Pi.single i 1)) hp.fderiv_eq

lemma interior_calc (z : Pt) (hz : z ∈ dom) : ContDiffAt ℝ 2 u z ∧ lap u z = L z := by
  by_cases hp : 0 < z 1
  · have he : u =ᶠ[𝓝 z] prodXY (fun t => bump t) g := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 1)).mem_nhds hp] with w hw
      simp [u, prodXY, max_eq_left hw.le]
    have hf : ContDiff ℝ 2 (prodXY (fun t => bump t) g) :=
      (bump.contDiff.comp (contDiff_apply ℝ _ 0)).mul (g_smooth.comp (contDiff_apply ℝ _ 1))
    exact ⟨hf.contDiffAt.congr_of_eventuallyEq he, by
      rw [lap_local he, lap_prod _ _ bump.contDiff g_smooth]
      simp [L, max_eq_left hp.le]⟩
  have h_alt : z 1 < 0 ∨ 1 < z 0 := by
    rcases hz with (h|h)|h
    · exact (hp h.2.1).elim
    · exact Or.inr h.1.1
    · exact Or.inl h.2.2
  have he : u =ᶠ[𝓝 z] (fun _ => 0) := by
    rcases h_alt with ht | hs
    · filter_upwards [(isOpen_lt (continuous_apply 1) continuous_const).mem_nhds ht] with w hw
      simp [u,max_eq_right hw.le,g_zero]
    · have h := (bump_zero_near (t := z 0) (by linarith [le_abs_self (z 0)])).comp_tendsto
          ((continuous_apply 0 : Continuous (fun w : Pt => w 0)).tendsto z)
      filter_upwards [h] with w hw using by simp_all [u, Function.comp_def]
  refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
  rw [lap_local he]
  have h0 (i : Fin 2) : partialAt (fun _ => 0) i = (fun _ => 0) := by funext w; simp [partialAt]
  simp only [lap, h0, Finset.sum_const_zero]
  simp [L, max_eq_right (le_of_not_gt hp), g_zero, g_second_zero]

end SlitDomain

namespace SlitDomain

def line (t : ℝ) : Pt := ![0,t]
lemma line_cont : Continuous line := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [line, continuous_const, continuous_id']

lemma no_extension (D : Pt → Pt →L[ℝ] ℝ) (hc : ContinuousOn D (closure dom))
    (hD : ∀ z ∈ dom, D z = fderiv ℝ u z) : False := by
  let v : Pt := Pi.single 1 1
  have closed_trace (c : ℝ) : IsClosed {t : ℝ | line t ∈ closure dom ∧ D (line t) v = c} :=
    (isClosed_closure.isClosed_eq (hc.clm_apply continuousOn_const) continuousOn_const).preimage line_cont
  have from_above : Ioo 0 (1/4 : ℝ) ⊆ {t : ℝ | line t ∈ closure dom ∧ D (line t) v = 1} := by
    intro t ht
    obtain ⟨ht,hq⟩ := ht
    have hd : line t ∈ dom := Or.inl (Or.inl (by
      change ((-2 : ℝ) < 0 ∧ 0 < 2) ∧ 0 < t ∧ t < 2
      exact ⟨by norm_num, ht, by linarith⟩))
    have hb0 : (fun w : Pt => bump (w 0)) =ᶠ[𝓝 (line t)] (fun _ => 1) :=
      bump.eventuallyEq_one.comp_tendsto ((continuous_apply 0 : Continuous (fun w : Pt => w 0)).tendsto (line t))
    have hbt : (fun w : Pt => bump (w 1)) =ᶠ[𝓝 (line t)] (fun _ => 1) :=
      (bump.eventuallyEq_one_of_mem_ball (x := t) (by simpa [bump, mem_ball, Real.dist_eq, abs_of_pos ht] using hq)).comp_tendsto
        ((continuous_apply 1 : Continuous (fun w : Pt => w 1)).tendsto (line t))
    have hpos : ∀ᶠ w : Pt in 𝓝 (line t), 0 < w 1 :=
      (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds ht
    have he : u =ᶠ[𝓝 (line t)] (fun w : Pt => w 1) := by
      filter_upwards [hb0,hbt,hpos] with w h0 h1 hpos'
      simp [u, g, max_eq_left hpos'.le, h0, h1]
    refine ⟨subset_closure hd, ?_⟩
    rw [hD _ hd, he.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) 1 (line t)).fderiv]
    simp [v]
  have from_below : Ioo (-(1/4) : ℝ) 0 ⊆ {t : ℝ | line t ∈ closure dom ∧ D (line t) v = 0} := by
    intro t ht
    obtain ⟨hq, ht⟩ := ht
    have hd : line t ∈ dom := Or.inr (by
      change ((-2 : ℝ) < 0 ∧ 0 < 2) ∧ -2 < t ∧ t < 0
      exact ⟨by norm_num, by linarith, ht⟩)
    have hneg : ∀ᶠ w : Pt in 𝓝 (line t), w 1 < 0 :=
      (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds ht
    have he : u =ᶠ[𝓝 (line t)] (fun _ => 0) := by
      filter_upwards [hneg] with w hw using by simp [u, max_eq_right hw.le, g_zero]
    refine ⟨subset_closure hd, ?_⟩
    rw [hD _ hd, he.fderiv_eq]
    simp
  have ha : (0 : ℝ) ∈ closure (Ioo 0 (1/4 : ℝ)) := by rw [closure_Ioo (by norm_num)]; norm_num
  have hb : (0 : ℝ) ∈ closure (Ioo (-(1/4) : ℝ) 0) := by rw [closure_Ioo (by norm_num)]; norm_num
  have h₁ := (closure_minimal from_above (closed_trace 1) ha).2
  have h₂ := (closure_minimal from_below (closed_trace 0) hb).2
  exact one_ne_zero (h₁.symm.trans h₂)

end SlitDomain

open SlitDomain in
theorem OMA.solution : type_of% @OMA.S_mo_206296.main := by
  intro hall
  obtain ⟨D,hc,hd⟩ := hall 2 dom u L dom_conn dom_open dom_bdd u_cont.continuousOn
    (fun z hz => (interior_calc z hz).1.contDiffWithinAt) L_cont.continuousOn
    (fun z hz => (interior_calc z hz).2.symm)
    (fun z hz => outside_dom (by simpa only [dom_open.interior_eq] using hz.2))
  exact no_extension D hc hd
