import OMAStatements.S_mo_137610

open Set Filter

/-- A convex `C^2` increasing bijection `G` of the line that dominates `V`, with its inverse. -/
theorem mo137610_key (V : ℝ → ℝ) (hV : ContDiff ℝ 2 V) :
    ∃ (G g g' Ginv : ℝ → ℝ),
      (∀ t, HasDerivAt G (g t) t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧ (∀ t, 1 ≤ g t) ∧
      (∀ t, 0 ≤ g' t) ∧ (∀ t, G t ≤ t * g t) ∧ G 0 = 0 ∧ (∀ x, V x ≤ G (1 + |x|)) ∧
      ContDiff ℝ 2 Ginv ∧ (∀ y, G (Ginv y) = y) ∧ Monotone Ginv ∧ (∀ t, Ginv (G t) = t) := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by norm_num)
  have hV' : Continuous (deriv V) := hV.continuous_deriv (by norm_num)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s, φ s = |deriv V s| + |deriv V (-s)| := ⟨_, fun _ => rfl⟩
  have hφc : Continuous φ := by
    have : φ = fun s => |deriv V s| + |deriv V (-s)| := funext hφ
    rw [this]
    exact hV'.abs.add (hV'.comp continuous_neg).abs
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => by
    rw [hφ]
    positivity
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ t, F t = |V 0| + ∫ s in (0 : ℝ)..t, φ s :=
    ⟨_, fun _ => rfl⟩
  have hF : ∀ t, HasDerivAt F (φ t) t := fun t => by
    have h := ((hφc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add |V 0|
    have e : F = fun t => |V 0| + ∫ s in (0 : ℝ)..t, φ s := funext hFdef
    rw [e]
    exact h
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have hF0 : F 0 = |V 0| := by
    rw [hFdef, intervalIntegral.integral_same, add_zero]
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = 1 + Real.exp (F t) := ⟨_, fun _ => rfl⟩
  have hge : g = fun t => 1 + Real.exp (F t) := funext hgdef
  have hgc : Continuous g := by
    rw [hge]
    exact continuous_const.add (Real.continuous_exp.comp hFc)
  have hg : ∀ t, HasDerivAt g (Real.exp (F t) * φ t) t := fun t => by
    rw [hge]
    exact ((hF t).exp).const_add 1
  have hg1 : ∀ t, 1 ≤ g t := fun t => by
    rw [hgdef]
    linarith [Real.exp_pos (F t)]
  have hg'0 : ∀ t, 0 ≤ Real.exp (F t) * φ t := fun t => mul_nonneg (Real.exp_pos _).le (hφ0 t)
  have hgmono : Monotone g := monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt)
    (fun t => by rw [(hg t).deriv]; exact hg'0 t)
  have hgi : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b => hgc.intervalIntegrable a b
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, ∀ t, G t = ∫ s in (0 : ℝ)..t, g s := ⟨_, fun _ => rfl⟩
  have hGe : G = fun t => ∫ s in (0 : ℝ)..t, g s := funext hGdef
  have hG : ∀ t, HasDerivAt G (g t) t := fun t => by
    rw [hGe]
    exact (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG0 : G 0 = 0 := by
    rw [hGdef, intervalIntegral.integral_same]
  have hGt : ∀ t, G t ≤ t * g t := by
    intro t
    rcases le_total 0 t with h | h
    · have h1 := intervalIntegral.integral_mono_on h (hgi 0 t)
        (intervalIntegrable_const (c := g t)) (fun x hx => hgmono hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      rw [hGdef]
      exact h1
    · have h1 := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (c := g t)) (hgi t 0) (fun x hx => hgmono hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h1
      have e : G t = -∫ s in t..(0 : ℝ), g s := by
        rw [hGdef]
        exact intervalIntegral.integral_symm t 0
      rw [e]
      linarith
  have hGsm : StrictMono G := strictMono_of_deriv_pos
    (fun t => by rw [(hG t).deriv]; linarith [hg1 t])
  have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
  have hk : Monotone (fun t => G t - t) := monotone_of_deriv_nonneg
    (fun t => ((hG t).sub (hasDerivAt_id' t)).differentiableAt)
    (fun t => by
      have hd : deriv (fun t => G t - t) t = g t - 1 := ((hG t).sub (hasDerivAt_id' t)).deriv
      rw [hd]
      linarith [hg1 t])
  have hGge : ∀ t, 0 ≤ t → t ≤ G t := fun t ht => by
    have h := hk ht
    simp only [hG0] at h
    linarith
  have hGle : ∀ t, t ≤ 0 → G t ≤ t := fun t ht => by
    have h := hk ht
    simp only [hG0] at h
    linarith
  have hsurj : Function.Surjective G := hGc.surjective
    (tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono (fun t ht => hGge t ht)) tendsto_id)
    (tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono (fun t ht => hGle t ht)) tendsto_id)
  have hGC2 : ContDiff ℝ 2 G := by
    have h1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr ⟨fun t => (hg t).differentiableAt, by
      have e : deriv g = fun t => Real.exp (F t) * φ t := funext (fun t => (hg t).deriv)
      rw [e]
      exact (Real.continuous_exp.comp hFc).mul hφc⟩
    have h2 : ContDiff ℝ (1 + 1) G := contDiff_succ_iff_deriv.mpr
      ⟨fun t => (hG t).differentiableAt, by simp, by
        have e : deriv G = g := funext (fun t => (hG t).deriv)
        rw [e]
        exact h1⟩
    rwa [one_add_one_eq_two] at h2
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃o ℝ, ∀ t, e t = G t :=
    ⟨hGsm.orderIsoOfSurjective G hsurj, fun _ => rfl⟩
  have hes : ∀ y, G (e.symm y) = y := fun y => by rw [← he, e.apply_symm_apply]
  have hinv : ContDiff ℝ 2 (fun y => e.symm y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have hfun : (e.toHomeomorph.toOpenPartialHomeomorph : ℝ → ℝ) = G := funext he
    have hd : HasDerivAt (e.toHomeomorph.toOpenPartialHomeomorph : ℝ → ℝ) (g (e.symm y))
        (e.toHomeomorph.toOpenPartialHomeomorph.symm y) := by
      rw [hfun]
      exact hG (e.symm y)
    have hcd : ContDiffAt ℝ 2 (e.toHomeomorph.toOpenPartialHomeomorph : ℝ → ℝ)
        (e.toHomeomorph.toOpenPartialHomeomorph.symm y) := by
      rw [hfun]
      exact hGC2.contDiffAt
    exact OpenPartialHomeomorph.contDiffAt_symm_deriv
      e.toHomeomorph.toOpenPartialHomeomorph (by linarith [hg1 (e.symm y)])
      (by simp) hd hcd
  -- domination of V
  have hh1 : Monotone (fun t => F t - V t) := monotone_of_deriv_nonneg
    (fun t => ((hF t).sub (hV1 t).hasDerivAt).differentiableAt)
    (fun t => by
      have hd : deriv (fun t => F t - V t) t = φ t - deriv V t :=
        ((hF t).sub (hV1 t).hasDerivAt).deriv
      rw [hd, hφ]
      linarith [le_abs_self (deriv V t), abs_nonneg (deriv V (-t))])
  have hVneg : ∀ t, HasDerivAt (fun s => V (-s)) (deriv V (-t) * -1) t := fun t =>
    (hV1 (-t)).hasDerivAt.comp t (hasDerivAt_neg' t)
  have hh2 : Monotone (fun t => F t - V (-t)) := monotone_of_deriv_nonneg
    (fun t => ((hF t).sub (hVneg t)).differentiableAt)
    (fun t => by
      have hd : deriv (fun t => F t - V (-t)) t = φ t - deriv V (-t) * -1 :=
        ((hF t).sub (hVneg t)).deriv
      rw [hd, hφ]
      linarith [neg_abs_le (deriv V (-t)), abs_nonneg (deriv V t)])
  have hVF : ∀ x, V x ≤ F |x| := by
    intro x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      have h1 := hh1 h
      simp only [hF0] at h1
      linarith [le_abs_self (V 0)]
    · rw [abs_of_nonpos h]
      have h1 := hh2 (neg_nonneg.mpr h)
      simp only [hF0, neg_zero, neg_neg] at h1
      linarith [le_abs_self (V 0)]
  have hFG : ∀ r, 0 ≤ r → F r ≤ G (1 + r) := by
    intro r hr
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hgi 0 r) (hgi r (1 + r))
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..r, g s :=
      intervalIntegral.integral_nonneg hr (fun u _ => by linarith [hg1 u])
    have h2 := intervalIntegral.integral_mono_on (by linarith : r ≤ 1 + r)
      (intervalIntegrable_const (c := g r)) (hgi r (1 + r)) (fun x hx => hgmono hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_right, one_mul] at h2
    have h3 : F r ≤ g r := by
      rw [hgdef]
      linarith [Real.add_one_le_exp (F r)]
    rw [hGdef]
    linarith
  exact ⟨G, g, fun t => Real.exp (F t) * φ t, fun y => e.symm y, hG, hg, hg1, hg'0, hGt, hG0,
    fun x => (hVF x).trans (hFG |x| (abs_nonneg x)), hinv, hes, e.symm.monotone,
    fun t => by
      show e.symm (G t) = t
      rw [← he, e.symm_apply_apply]⟩

theorem OMA.solution : type_of% @OMA.S_mo_137610.main := by
  intro a b _ hex
  obtain ⟨V, hV, ⟨c, hc, hLV⟩, hcoer⟩ := hex
  obtain ⟨G, g, g', Ginv, hG, hg, hg1, hg'0, hGt, hG0, hdom, hinv, hGinv, hmono, hinvG⟩ :=
    mo137610_key V hV
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ, ∀ x, W x = Ginv (V x) := ⟨_, fun _ => rfl⟩
  have hW : ContDiff ℝ 2 W := by
    have e : W = fun x => Ginv (V x) := funext hWdef
    rw [e]
    exact hinv.comp hV
  have hW1 : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW2 : Differentiable ℝ (deriv W) := hW.differentiable_deriv_two
  have hVW : ∀ x, V x = G (W x) := fun x => by rw [hWdef, hGinv]
  have hd1 : ∀ x, HasDerivAt V (g (W x) * deriv W x) x := fun x => by
    have h := (hG (W x)).comp x (hW1 x).hasDerivAt
    have e : G ∘ W = V := funext (fun y => (hVW y).symm)
    rwa [e] at h
  have hdV : deriv V = fun x => g (W x) * deriv W x := funext (fun x => (hd1 x).deriv)
  have hd2 : ∀ x, HasDerivAt (deriv V)
      (g' (W x) * deriv W x * deriv W x + g (W x) * deriv (deriv W) x) x := fun x => by
    rw [hdV]
    have h1 : HasDerivAt (fun y => g (W y)) (g' (W x) * deriv W x) x :=
      (hg (W x)).comp x (hW1 x).hasDerivAt
    exact h1.mul (hW2 x).hasDerivAt
  have hGinv0 : Ginv 0 = 0 := by
    have h := hinvG 0
    rwa [hG0] at h
  obtain ⟨R, hR⟩ := hcoer 0
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    hW.continuous.continuousOn
  refine ⟨W, ⟨hW, ⟨c, hc, fun x => ?_⟩, fun M => ?_⟩, 1, |B| + 1, fun x => ?_⟩
  · have h := hLV x
    rw [(hd2 x).deriv, (hd1 x).deriv] at h
    have hgpos : 0 < g (W x) := by linarith [hg1 (W x)]
    have hv : V x ≤ W x * g (W x) := (hVW x).le.trans (hGt (W x))
    have hcv : c * V x ≤ c * (W x * g (W x)) := mul_le_mul_of_nonneg_left hv hc.le
    have hnn : 0 ≤ b x ^ 2 / 2 * (g' (W x) * deriv W x * deriv W x) := by
      have h1 : 0 ≤ g' (W x) * deriv W x * deriv W x := by
        rw [mul_assoc]
        exact mul_nonneg (hg'0 (W x)) (mul_self_nonneg _)
      exact mul_nonneg (by positivity) h1
    have key : g (W x) * (a x * deriv W x + b x ^ 2 / 2 * deriv (deriv W) x) ≤
        g (W x) * (c * W x) := by
      linarith
    exact le_of_mul_le_mul_left key hgpos
  · obtain ⟨R', hR'⟩ := hcoer (G M)
    refine ⟨R', fun x hx => ?_⟩
    have h := hmono (hR' x hx)
    rw [hinvG] at h
    rw [hWdef]
    exact h
  · rw [pow_one]
    have hup : W x ≤ 1 + |x| := by
      have h := hmono (hdom x)
      rw [hinvG] at h
      rw [hWdef]
      exact h
    by_cases hx : R < |x|
    · have h0 : 0 ≤ W x := by
        have h := hmono (hR x hx)
        rw [hGinv0] at h
        rw [hWdef]
        exact h
      rw [abs_of_nonneg h0]
      nlinarith [abs_nonneg B, abs_nonneg x]
    · have hx' : x ∈ Icc (-|R|) |R| := by
        rw [mem_Icc, ← abs_le]
        exact (not_lt.mp hx).trans (le_abs_self R)
      have h := hB x hx'
      rw [Real.norm_eq_abs] at h
      nlinarith [abs_nonneg x, le_abs_self B, abs_nonneg B]
