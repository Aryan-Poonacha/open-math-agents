import OMAStatements.S_mo_369299

open Set Filter Metric Asymptotics
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def pathMap {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (Y : C(I, E →L[ℝ] E)) : E →L[ℝ] C(I, E) :=
  let D : E →ₗ[ℝ] C(I,E) :=
    { toFun := fun h => ⟨fun t => Y t h, Y.continuous.clm_apply continuous_const⟩
      map_add' := fun a b => ContinuousMap.ext fun t => (Y t).map_add a b
      map_smul' := fun a b => ContinuousMap.ext fun t => (Y t).map_smul a b }
  D.mkContinuous ‖Y‖ fun h =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((Y t).le_opNorm h).trans (mul_le_mul_of_nonneg_right (Y.norm_coe_le_norm t) (norm_nonneg h))

private theorem uniform_taylor {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {v : E → C(I,E)} (hv : ∀ t, ContDiff ℝ 1 (fun z => v z t))
    (hA : Continuous (fun p : I × E => fderiv ℝ (fun z => v z p.1) p.2))
    (g : C(I,E)) {a : ℝ} (ha : 0 < a) :
    ∃ r > 0, ∀ t z, ‖z‖ < r →
      ‖v (g t + z) t - v (g t) t - fderiv ℝ (fun y => v y t) (g t) z‖ ≤ a * ‖z‖ := by
  let A (t : I) (x : E) := fderiv ℝ (fun y => v y t) x
  let U : Set (I × E) := {p | ‖A p.1 (g p.1 + p.2) - A p.1 (g p.1)‖ < a}
  have hopen : IsOpen U := isOpen_lt
    (((hA.comp (continuous_fst.prodMk ((g.continuous.comp continuous_fst).add continuous_snd))).sub
      (hA.comp (continuous_fst.prodMk (g.continuous.comp continuous_fst)))).norm) continuous_const
  have hsub : (univ : Set I) ×ˢ ({0} : Set E) ⊆ U := by
    rintro ⟨t,z⟩ ⟨_,rfl : z = 0⟩
    simpa [U] using ha
  obtain ⟨T,B,_,hB,hT,h0,hTB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hB 0 (h0 (mem_singleton 0))
  refine ⟨r,hr,fun t z hz => ?_⟩
  have hbound (y : E) (hy : y ∈ ball (g t) r) : ‖A t y - A t (g t)‖ ≤ a := by
    have hm : y - g t ∈ ball 0 r := by simpa [mem_ball, dist_eq_norm] using hy
    have hh := hTB (show (t,y-g t) ∈ T ×ˢ B from ⟨hT (mem_univ _),hb hm⟩)
    apply le_of_lt
    simpa [U] using hh
  have hy : g t + z ∈ ball (g t) r := by simpa [mem_ball, dist_eq_norm] using hz
  simpa [A] using (convex_ball (g t) r).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun p => v p t) (φ := A t (g t))
    (fun y _ => ((hv t).differentiable (by norm_num)) y) hbound (mem_ball_self hr) hy

private theorem primitive_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (c : F) {f : ℝ → F} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => c + ∫ u in (0 : ℝ)..s, f u) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add c

omit [NormedSpace ℝ E] in
private theorem defect_bound {f : E → E} {K : ℝ≥0} (hL : LipschitzWith K f)
    (p q b d : E) {e : ℝ} (hr : ‖f (q+b) - f q - d‖ ≤ e) :
    ‖f p - f q - d‖ ≤ K * ‖p - q - b‖ + e := by
  calc
    _ = ‖(f p - f (q+b)) + (f (q+b) - f q - d)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le ..).trans (add_le_add (by
      simpa [dist_eq_norm, sub_add_eq_sub_sub] using hL.dist_le_mul p (q+b)) hr)

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_369299.main := by
  intro E _ _ _ τ hτ v ⟨K,hK⟩ hv hA X Y
  dsimp only
  intro hX hY x
  let I := Icc (0 : ℝ) τ
  let c := projIcc 0 τ hτ.le
  have hc : Continuous c := continuous_projIcc
  let V (t : ℝ) (q : E) := v q (c t)
  let U (q : E) (t : ℝ) := V t (X q (c t))
  let B (t : ℝ) := (fderiv ℝ (fun z => V t z) (X x (c t))).comp (Y x (c t))
  have hU (q : E) : Continuous (U q) := (hK.continuous.comp ((X q).continuous.comp hc)).eval hc
  have hB : Continuous B :=
    (hA.comp (hc.prodMk ((X x).continuous.comp hc))).clm_comp ((Y x).continuous.comp hc)
  let P (q : E) (t : ℝ) := q + ∫ s in (0 : ℝ)..t, U q s
  let Q (t : ℝ) := ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, B s
  have dP (q t) : HasDerivAt (P q) (U q t) t := primitive_deriv _ (hU q) t
  have dQ (t) : HasDerivAt Q (B t) t := primitive_deriv _ hB t
  have hP (q) (t : I) : P q t = X q t := (hX q t).symm
  have hQ (t : I) : Q t = Y x t := (hY x t).symm
  have hLt (t : ℝ) : LipschitzWith K (V t) :=
    LipschitzWith.of_dist_le_mul fun p q =>
      (ContinuousMap.dist_apply_le_dist (f := v p) (g := v q) (c t)).trans (hK.dist_le_mul _ _)
  refine ⟨pathMap (Y x), ?_, fun _ _ => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  let L : ℝ := K + 1
  let M := ‖Y x‖ + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith [K.coe_nonneg]
  have hM : 0 < M := by dsimp [M]; positivity
  let a := ε / (M * Real.exp (L*τ))
  have ha : 0 < a := div_pos hε (mul_pos hM (Real.exp_pos _))
  obtain ⟨r, hr, hrem⟩ := uniform_taylor hv hA (X x) ha
  filter_upwards [ball_mem_nhds (0 : E) (div_pos hr hM)] with h hh
  have hh' : M * ‖h‖ < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (by simpa [mem_ball, dist_eq_norm] using hh)
  have hYh (t : I) : ‖Y x t h‖ ≤ M * ‖h‖ :=
    ((Y x t).le_opNorm h).trans (mul_le_mul_of_nonneg_right
      (((Y x).norm_coe_le_norm t).trans (by dsimp [M]; linarith)) (norm_nonneg _))
  let R (t : ℝ) := P (x+h) t - P x t - Q t h
  let R' (t : ℝ) := U (x+h) t - U x t - B t h
  have hR (t : ℝ) : HasDerivAt R (R' t) t := by
    simpa [R, R', Pi.sub_def] using ((dP (x+h) t).sub (dP x t)).sub ((dQ t).clm_apply (hasDerivAt_const t h))
  let b := a * (M * ‖h‖)
  have hb : 0 ≤ b := mul_nonneg ha.le (mul_nonneg hM.le (norm_nonneg _))
  have hbound (t : ℝ) (ht : t ∈ Ico 0 τ) : ‖R' t‖ ≤ L * ‖R t‖ + b := by
    let s : I := ⟨t, ht.1, ht.2.le⟩
    have hcs : c t = s := projIcc_of_mem _ s.2
    have hloc := hrem s (Y x s h) (lt_of_le_of_lt (hYh s) hh')
    have hloc' : ‖V t (X x s + Y x s h) - V t (X x s) - B t h‖ ≤ b := by
      simpa [V, B, hcs, b] using hloc.trans (mul_le_mul_of_nonneg_left (hYh s) ha.le)
    have he := defect_bound (hLt t) (X (x+h) s) (X x s) (Y x s h) (B t h) hloc'
    change ‖U (x+h) t - U x t - B t h‖ ≤ L * ‖P (x+h) s - P x s - Q s h‖ + b
    rw [hP, hP, hQ]
    simpa only [U,hcs] using he.trans (add_le_add
      (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ L by dsimp [L]; linarith) (norm_nonneg _)) le_rfl)
  have hinit : ‖R 0‖ ≤ 0 := by simp [R,P,Q]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := R) (f' := R') (continuous_iff_continuousAt.mpr fun t => (hR t).continuousAt).continuousOn
    (fun t _ => (hR t).hasDerivWithinAt) hinit hbound
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro t
  change ‖X (x+h) t - X x t - Y x t h‖ ≤ ε * ‖h‖
  rw [← hP, ← hP, ← hQ]
  calc
    ‖R t‖ ≤ gronwallBound 0 L b t := by simpa using hg t t.2
    _ ≤ gronwallBound 0 L b τ := gronwallBound_mono le_rfl hb (by linarith) t.2.2
    _ ≤ ε * ‖h‖ := by
      rw [gronwallBound_of_K_ne_0 (by linarith : L ≠ 0)]
      simp only [zero_mul, zero_add]
      calc
        b / L * (Real.exp (L*τ)-1) ≤ b / L * Real.exp (L*τ) := by
          gcongr
          linarith
        _ ≤ b * Real.exp (L*τ) := by
          gcongr
          exact div_le_self hb hL
        _ = _ := by dsimp [b,a]; field_simp
