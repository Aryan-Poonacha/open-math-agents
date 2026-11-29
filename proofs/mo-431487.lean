import OMAStatements.S_mo_431487

open OMA.S_mo_431487 Set Filter
open scoped Topology

private theorem hasModulus {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : UniformContinuous f) (hb : ∀ a b, dist (f a) (f b) ≤ 2) :
    ∃ ω : ℝ → ℝ, ω 0 = 0 ∧ MonotoneOn ω (Ici 0) ∧ ContinuousWithinAt ω (Ici 0) 0 ∧
      ∀ x y, dist (f x) (f y) ≤ ω (dist x y) := by
  let D (t : ℝ) : Set ℝ := insert 0 {v | ∃ a b, dist a b ≤ t ∧ v = dist (f a) (f b)}
  have nonempty (t) : (D t).Nonempty := ⟨0, Or.inl rfl⟩
  have bounded (t) : BddAbove (D t) := by
    refine ⟨2, ?_⟩
    rintro v (rfl | ⟨a, b, _, rfl⟩)
    · norm_num
    · exact hb a b
  have pos (t) : 0 ≤ sSup (D t) := le_csSup (bounded t) (Or.inl rfl)
  have h0 : sSup (D 0) = 0 := by
    apply le_antisymm _ (pos 0)
    apply csSup_le (nonempty 0)
    rintro v (rfl | ⟨a, b, hab, rfl⟩)
    · rfl
    · have : a = b := dist_le_zero.mp hab
      simp [this]
  refine ⟨fun t => sSup (D t), h0, ?_, ?_, ?_⟩
  · intro s _ t _ hst
    apply csSup_le_csSup (bounded t) (nonempty s)
    rintro v (hv | ⟨a, b, hab, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨a, b, hab.trans hst, rfl⟩
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos hε)
    refine ⟨η, hη, ?_⟩
    intro t ht hdist
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ t from ht)] at hdist
    simp only [h0, Real.dist_eq, sub_zero, abs_of_nonneg (pos t)]
    refine lt_of_le_of_lt (csSup_le (nonempty t) ?_) (half_lt_self hε)
    rintro v (rfl | ⟨a, b, hab, rfl⟩)
    · positivity
    · exact (h (hab.trans_lt hdist)).le
  · intro a b
    exact le_csSup (bounded _) (Or.inr ⟨a, b, le_rfl, rfl⟩)

private noncomputable def wave (x : ℝ) := x * Real.cos (Real.exp x⁻¹ * Real.pi)

private theorem wave_bound (x : ℝ) : |wave x| ≤ |x| := by
  simpa [wave, abs_mul] using mul_le_mul_of_nonneg_left
    (Real.abs_cos_le_one (Real.exp x⁻¹ * Real.pi)) (abs_nonneg x)

private theorem wave_cont : Continuous wave := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto wave (𝓝 0) (𝓝 (wave 0))
    rw [show wave 0 = 0 by simp [wave]]
    apply squeeze_zero_norm wave_bound
    simpa using (continuous_abs.tendsto (0 : ℝ))
  · unfold wave
    fun_prop (disch := assumption)

private noncomputable def pt (i : ℕ) : ℝ := (Real.log (i + 4 : ℝ))⁻¹

private theorem log_large (i : ℕ) : 1 < Real.log (i + 4 : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).2 (by linarith [Real.exp_one_lt_three, Nat.cast_nonneg (α := ℝ) i])

private theorem pt_anti : StrictAnti pt := by
  intro i j hij
  apply (inv_lt_inv₀ (by linarith [log_large j]) (by linarith [log_large i])).2
  apply Real.log_lt_log (by positivity)
  exact_mod_cast Nat.add_lt_add_right hij 4

private theorem pt_mem (i : ℕ) : pt i ∈ Icc (-1 : ℝ) 1 := by
  have h := log_large i
  have hp : 0 < Real.log (i + 4 : ℝ) := by linarith
  exact ⟨by dsimp [pt]; linarith [inv_pos.mpr hp], (inv_le_one₀ hp).2 h.le⟩

private theorem wave_pt (i : ℕ) : wave (pt i) = pt i * (-1 : ℝ)^i := by
  have h : Real.exp (pt i)⁻¹ = (i+4 : ℕ) := by
    simp [pt, Real.exp_log (by positivity : 0 < (i:ℝ) + 4)]
  rw [wave, h, Real.cos_nat_mul_pi, pow_add]
  norm_num

private abbrev E := EuclideanSpace ℝ (Fin 1)

private noncomputable def point (i : ℕ) : cube 1 1 :=
  ⟨PiLp.single 2 0 (pt i), by
    intro j
    have : j = 0 := Subsingleton.elim _ _
    simpa [this] using pt_mem i⟩

private noncomputable def target (x : cube 1 1) : E :=
  PiLp.single 2 0 (wave (x.val 0))

private theorem target_uniform : UniformContinuous target := by
  have hw := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-1 : ℝ) 1) wave_cont.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hw'⟩ := Metric.uniformContinuousOn_iff.mp hw ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b hab
  simp only [target, PiLp.dist_single_same]
  exact hw' _ (a.property 0) _ (b.property 0)
    ((PiLp.dist_apply_le a.val b.val 0).trans_lt hab)

private theorem target_bound (a b : cube 1 1) : dist (target a) (target b) ≤ 2 := by
  simp only [target, PiLp.dist_single_same, Real.dist_eq]
  have h (x : cube 1 1) : |wave (x.val 0)| ≤ 1 :=
    (wave_bound _).trans (abs_le.mpr (x.property 0))
  have ha := abs_le.mp (h a)
  have hb := abs_le.mp (h b)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem emptySpan {N : ℕ} (e : Fin N × Bool → ℝ) :
    ∃ j : Fin (2*N+1), ∀ k, e k ∉ Icc (pt (2*j.val+1)) (pt (2*j.val)) := by
  classical
  by_contra! h
  choose tag htag using h
  obtain ⟨u,v,huv,huv'⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    omega)
  have separated {i j : Fin (2*N+1)} (hlt : i < j) (he : tag i = tag j) : False := by
    have h₁ := (htag i).1
    have h₂ := (htag j).2
    rw [he] at h₁
    exact (pt_anti (show 2*i.val+1 < 2*j.val by change i.val < j.val at hlt; omega)).not_ge
      (h₁.trans h₂)
  rcases lt_or_gt_of_ne huv with h | h
  · exact separated h huv'
  · exact separated h huv'.symm

private theorem sameOnSpan {N : ℕ} (a b : Fin N → Fin 1 → ℝ) (k : Fin N → E) :
    ∃ j : Fin (2*N+1), boxSum a b k (point (2*j.val)).val =
      boxSum a b k (point (2*j.val+1)).val := by
  classical
  let e (k : Fin N × Bool) := if k.2 then a k.1 0 else b k.1 0
  obtain ⟨j, hj⟩ := emptySpan e
  refine ⟨j, Finset.sum_congr rfl ?_⟩
  intro i _
  have ha := hj (i,true)
  have hb := hj (i,false)
  simp only [e, if_true, Bool.false_eq_true, if_false, mem_Icc, not_and] at ha hb
  have horder := (pt_anti (Nat.lt_succ_self (2*j.val))).le
  have hiff : (pt (2*j.val) ∈ Icc (a i 0) (b i 0)) ↔
      (pt (2*j.val+1) ∈ Icc (a i 0) (b i 0)) := by
    simp only [mem_Icc]
    grind
  have hbox : (∀ l, (point (2*j.val)).val l ∈ Icc (a i l) (b i l)) ↔
      (∀ l, (point (2*j.val+1)).val l ∈ Icc (a i l) (b i l)) := by
    simpa [Fin.forall_fin_one, point] using hiff
  simp only [hbox]

private theorem errorLower {N : ℕ} (a b : Fin N → Fin 1 → ℝ) (k : Fin N → E)
    (δ : ℝ) (herr : ∀ x : cube 1 1, ‖boxSum a b k x.val - target x‖ ≤ δ) :
    pt (4*N+1) ≤ δ := by
  obtain ⟨j, hj⟩ := sameOnSpan a b k
  have err (i : ℕ) : |(boxSum a b k (point i).val) 0 - wave (pt i)| ≤ δ := by
    have h := (PiLp.norm_apply_le (boxSum a b k (point i).val - target (point i)) 0).trans
      (herr (point i))
    simpa [target, point, Real.norm_eq_abs] using h
  have h₁ := err (2*j.val)
  have h₂ := err (2*j.val+1)
  rw [hj, wave_pt, pow_mul] at h₁
  rw [wave_pt, pow_succ, pow_mul] at h₂
  norm_num at h₁ h₂
  have h₃ := pt_anti.antitone (show 2*j.val+1 ≤ 4*N+1 by have := j.isLt; omega)
  have h₄ := (pt_anti (Nat.lt_succ_self (2*j.val))).le
  have h₅ := (abs_le.mp h₁).1
  have h₆ := (abs_le.mp h₂).2
  linarith

private theorem eventually_small (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (-r) < pt (4*N+1) := by
  have ht : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)^r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const (show 0 < (2*c)⁻¹ by positivity),
    eventually_ge_atTop 6] with N h hN
  have h6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hpow := Real.rpow_pos_of_pos hpos r
  have hlog : Real.log (((4*N+1:ℕ):ℝ)+4) ≤ 2 * Real.log N := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith [sq_nonneg ((N:ℝ)-6)]
  change Real.log N / (N : ℝ)^r < (2*c)⁻¹ at h
  have h' : 2*c * Real.log N < (N:ℝ)^r := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hpow (by positivity)] at h
    linarith
  rw [pt, Real.rpow_neg hpos.le, ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_lt_div_iff₀ hpow (by linarith [log_large (4*N+1)])).2
  nlinarith [mul_le_mul_of_nonneg_left hlog hc.le]

theorem OMA.solution : type_of% @OMA.S_mo_431487.main := by
  intro hyp
  obtain ⟨r, hr, h⟩ := hyp 1 (by norm_num) 1 1 (by decide) (by decide)
  obtain ⟨ω,hω,hm,hcont,hbound⟩ := hasModulus target target_uniform target_bound
  obtain ⟨c,hc,N₀,happrox⟩ := h ω hω hm hcont
  obtain ⟨N,hN,hlarge,hpos⟩ := ((eventually_small r c hr hc).and
    ((eventually_ge_atTop N₀).and (eventually_gt_atTop 0))).exists
  obtain ⟨a,b,k,δ,hrate,herr⟩ := happrox N hlarge hpos target target_uniform hbound
  exact (errorLower a b k δ herr).not_gt (hrate.trans hN)
