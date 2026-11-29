import OMAStatements.S_mo_512628

open Filter Topology

universe u

/-- If `T ∘ g` is continuous for every entire `g`, then `T ∘ g` is holomorphic with derivative
`T ∘ g'`. -/
theorem mo512628_L {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (T : B →ₗ[ℂ] ℂ)
    (H : ∀ g : ℂ → B, Differentiable ℂ g → Continuous (fun z => T (g z)))
    (g : ℂ → B) (hg : Differentiable ℂ g) (c : ℂ) :
    HasDerivAt (fun z => T (g z)) (T (deriv g c)) c := by
  have hd : Differentiable ℂ (dslope g c) := by
    have h := (Complex.differentiableOn_dslope (f := g) (s := Set.univ) (c := c)
      Filter.univ_mem).mpr hg.differentiableOn
    exact differentiableOn_univ.mp h
  have hc : ContinuousAt (fun z => T (dslope g c z)) c := (H (dslope g c) hd).continuousAt
  have ht : Tendsto (fun z => T (dslope g c z)) (𝓝[≠] c) (𝓝 (T (deriv g c))) := by
    have h := hc.tendsto
    simp only [dslope_same] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [dslope_of_ne _ hz, slope_def_module, slope_def_module, map_smul, map_sub]

theorem mo512628_iter {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (T : B →ₗ[ℂ] ℂ)
    (H : ∀ g : ℂ → B, Differentiable ℂ g → Continuous (fun z => T (g z))) :
    ∀ (k : ℕ) (g : ℂ → B), Differentiable ℂ g →
      iteratedDeriv k (fun z => T (g z)) = fun z => T (iteratedDeriv k g z) := by
  intro k
  induction k with
  | zero =>
    intro g _
    simp only [iteratedDeriv_zero]
  | succ k ih =>
    intro g hg
    have hderiv : deriv (fun z => T (g z)) = fun z => T (deriv g z) :=
      funext (fun c => (mo512628_L T H g hg c).deriv)
    have hg' : Differentiable ℂ (deriv g) :=
      differentiableOn_univ.mp (hg.differentiableOn.deriv isOpen_univ)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv]
    exact ih (deriv g) hg'

theorem OMA.solution : type_of% @OMA.S_mo_512628.main := by
  intro B _ _ _ T hT
  by_contra hcon
  have H : ∀ g : ℂ → B, Differentiable ℂ g → Continuous (fun z => T (g z)) := by
    intro g hg
    by_contra hng
    exact hcon ⟨Set.univ, isOpen_univ, g, hg.differentiableOn,
      fun h => hng (continuousOn_univ.mp h)⟩
  have hy : ∀ n : ℕ, ∃ y : B, T y = 1 ∧ ‖y‖ ≤ 1 / (n.factorial : ℝ) := by
    intro n
    have hex : ∃ x : B, (n.factorial : ℝ) * ‖x‖ < ‖T x‖ := by
      by_contra h
      exact hT ⟨n.factorial, fun x => not_lt.mp (fun hx => h ⟨x, hx⟩)⟩
    obtain ⟨x, hx⟩ := hex
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hTx : T x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact absurd hx (not_lt.mpr (by positivity))
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    refine ⟨(T x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hTx], ?_⟩
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_one_div, le_div_iff₀ hf, mul_comm]
    exact hx.le
  choose y hTy hny using hy
  obtain ⟨p, hpdef⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ B,
      ∀ n, p n = ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (y n) := ⟨_, fun _ => rfl⟩
  have hrad : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial (r : ℝ))
    rw [hpdef, ContinuousMultilinearMap.norm_mkPiRing, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (hny n) (by positivity)
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have h := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rwa [hrad] at h
  have hball : Metric.eball (0 : ℂ) ⊤ = Set.univ := by
    ext z
    simp
  have hf : Differentiable ℂ p.sum := by
    have h := hp.differentiableOn
    rw [hball] at h
    exact differentiableOn_univ.mp h
  have hder : ∀ n, iteratedDeriv n p.sum 0 = (n.factorial : ℂ) • y n := by
    intro n
    have h1 := hp.factorial_smul (1 : ℂ) n
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, hpdef, ContinuousMultilinearMap.mkPiRing_apply]
    simp only [Finset.prod_const_one, one_smul]
    exact (Nat.cast_smul_eq_nsmul ℂ n.factorial (y n)).symm
  have hTf : Differentiable ℂ (fun z => T (p.sum z)) :=
    fun c => (mo512628_L T H p.sum hf c).differentiableAt
  have hsum := Complex.hasSum_taylorSeries_of_entire hTf 0 1
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • ((1 : ℂ) - 0) ^ n •
      iteratedDeriv n (fun z => T (p.sum z)) 0 = 1 := by
    intro n
    rw [mo512628_iter T H n p.sum hf]
    simp only [hder n, map_smul, hTy n, sub_zero, one_pow, smul_eq_mul, mul_one, one_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos n).ne')
  have hs : Summable (fun _ : ℕ => (1 : ℂ)) := by
    have h := hsum.summable
    rwa [funext hterm] at h
  have h0 := hs.tendsto_atTop_zero
  exact zero_ne_one (tendsto_nhds_unique h0 tendsto_const_nhds)
