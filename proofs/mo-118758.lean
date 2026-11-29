import OMAStatements.S_mo_118758

open MeasureTheory Filter Topology

/-- From log u ≤ u - 1 at u = 1 / (D q): -q log q ≤ q log D + 1 / D. -/
theorem nml_le {q D : ℝ} (hq : 0 ≤ q) (hD : 0 < D) :
    Real.negMulLog q ≤ q * Real.log D + 1 / D := by
  rcases hq.eq_or_lt with rfl | hq
  · simp; positivity
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (D * q) by positivity)
    rw [one_div, Real.log_inv, Real.log_mul hD.ne' hq.ne'] at h
    have h3 := mul_le_mul_of_nonneg_left h hq.le
    have h4 : q * (D * q)⁻¹ = 1 / D := by field_simp
    rw [Real.negMulLog]
    nlinarith [h3, h4]

/-- Countably many itineraries carry all of ν, so finitely many of them carry mass at least
1 - ε. Their length-n prefixes give at most m + 1 names, each contributing at most 1 to H_n,
and the remaining names have total mass at most ε, contributing at most ε n log k + 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_118758.main := by
  intro X _ ν _ T hT k a ha hc1 _
  set itin : X → ℕ → Fin k := fun x j => a (T^[j] x) with hitin
  have hc : (Set.range itin).Countable := by
    refine ((Set.countable_univ (α := Fin k)).prod hc1).image
      (fun p : Fin k × (ℕ → Fin k) => fun j => if j = 0 then p.1 else p.2 (j - 1)) |>.mono ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(a x, fun j => a (T^[j + 1] x)), ⟨Set.mem_univ _, x, rfl⟩, funext fun j => ?_⟩
    rcases j with _ | j
    · simp [hitin]
    · simp [hitin]
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := ν)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨x0⟩ := hX
  have hk : 1 ≤ k := Fin.pos_iff_nonempty.2 ⟨a x0⟩
  set E : (n : ℕ) → (Fin n → Fin k) → Set X :=
    fun n w => {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} with hE
  have hmeasE : ∀ (n : ℕ) (w : Fin n → Fin k), MeasurableSet (E n w) := by
    intro n w
    have : E n w = ⋂ i : Fin n, (T^[i.val]) ⁻¹' {x | a x = w i} := by ext; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun i => (hT.measurable.iterate _) (ha _)
  have hmeasF : ∀ s : ℕ → Fin k, MeasurableSet (itin ⁻¹' {s}) := by
    intro s
    have : itin ⁻¹' {s} = ⋂ j : ℕ, (T^[j]) ⁻¹' {x | a x = s j} := by
      ext x; simp [hitin, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun j => (hT.measurable.iterate _) (ha _)
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨itin x0, x0, rfl⟩
  have hcov : (⋃ i, itin ⁻¹' {e i}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have : itin x ∈ Set.range e := he ▸ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩
  have hlim : Tendsto (fun m => ν (Set.accumulate (fun i => itin ⁻¹' {e i}) m)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_accumulate (μ := ν) (f := fun i => itin ⁻¹' {e i})
    rwa [hcov, measure_univ] at this
  have hq1 : ∀ n w, (ν (E n w)).toReal ≤ 1 := fun n w => by
    have := prob_le_one (μ := ν) (s := E n w)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rw [tendsto_order]
  refine ⟨fun δ hδ => Eventually.of_forall fun n => lt_of_lt_of_le hδ ?_, fun δ hδ => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun w _ =>
      Real.negMulLog_nonneg ENNReal.toReal_nonneg (hq1 n w)) (Nat.cast_nonneg n)
  set ε : ℝ := δ / (2 * (Real.log k + 1)) with hε
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hεpos : 0 < ε := by positivity
  have hεlog : ε * Real.log k < δ / 2 := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hlt : 1 - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simpa using hεpos)
  obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
  set G := Set.accumulate (fun i => itin ⁻¹' {e i}) m with hG
  have hGm : MeasurableSet G := by
    rw [hG, Set.accumulate_def]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => hmeasF _
  have hGc : (ν Gᶜ).toReal ≤ ε := by
    rw [prob_compl_eq_one_sub hGm]
    refine ENNReal.toReal_le_of_le_ofReal hεpos.le ?_
    have : 1 - ENNReal.ofReal ε < ν G := hm
    rw [tsub_le_iff_right, add_comm]
    calc (1 : ENNReal) ≤ (1 - ENNReal.ofReal ε) + ENNReal.ofReal ε := le_tsub_add
      _ ≤ ν G + ENNReal.ofReal ε := by gcongr
  have hbound : ∀ n : ℕ, (∑ w : Fin n → Fin k, Real.negMulLog (ν (E n w)).toReal) ≤
      (m + 2 : ℝ) + ε * (n * Real.log k) := by
    intro n
    let W : Finset (Fin n → Fin k) := (Finset.range (m + 1)).image (fun i t => e i t)
    have hsub : ∀ w ∉ W, E n w ⊆ Gᶜ := by
      intro w hw x hx hxG
      rw [hG, Set.mem_accumulate] at hxG
      obtain ⟨i, hi, hxi⟩ := hxG
      apply hw
      refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), funext fun t => ?_⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hxi
      rw [← hxi]
      exact hx t
    have hD : (0 : ℝ) < (k : ℝ) ^ n := by positivity
    have hsmall : ∑ w ∈ Finset.univ.filter (fun w => w ∉ W), (ν (E n w)).toReal ≤ ε := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ← measure_biUnion_finset
        (fun w _ w' _ hne => Set.disjoint_left.2 fun x h1 h2 =>
          hne (funext fun t => (h1 t).symm.trans (h2 t))) (fun w _ => hmeasE n w)]
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) hGc
      exact Set.iUnion₂_subset fun w hw => hsub w (Finset.mem_filter.1 hw).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => w ∈ W)]
    have h1 : ∑ w ∈ Finset.univ.filter (fun w => w ∈ W), Real.negMulLog (ν (E n w)).toReal ≤ m + 1 := by
      calc _ ≤ ∑ w ∈ Finset.univ.filter (fun w => w ∈ W), (1 : ℝ) :=
            Finset.sum_le_sum fun w _ => by
              simpa using nml_le (D := 1) ENNReal.toReal_nonneg one_pos (q := (ν (E n w)).toReal)
        _ ≤ m + 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (Finset.univ.filter (fun w => w ∈ W)).card ≤ m + 1 :=
            (Finset.card_le_card (fun w hw => (Finset.mem_filter.1 hw).2)).trans
              (Finset.card_image_le.trans (by simp))
          exact_mod_cast this
    have h2 : ∑ w ∈ Finset.univ.filter (fun w => w ∉ W), Real.negMulLog (ν (E n w)).toReal ≤
        ε * (n * Real.log k) + 1 := by
      calc _ ≤ ∑ w ∈ Finset.univ.filter (fun w => w ∉ W),
            ((ν (E n w)).toReal * Real.log ((k : ℝ) ^ n) + 1 / (k : ℝ) ^ n) :=
            Finset.sum_le_sum fun w _ => nml_le ENNReal.toReal_nonneg hD
        _ = (∑ w ∈ Finset.univ.filter (fun w => w ∉ W), (ν (E n w)).toReal) * (n * Real.log k) +
            (Finset.univ.filter (fun w => w ∉ W)).card * (1 / (k : ℝ) ^ n) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Real.log_pow, Finset.sum_const,
            nsmul_eq_mul]
        _ ≤ ε * (n * Real.log k) + 1 := by
          have hA := mul_le_mul_of_nonneg_right hsmall (by positivity : (0 : ℝ) ≤ n * Real.log k)
          have hc : ((Finset.univ.filter (fun w => w ∉ W)).card : ℝ) ≤ (k : ℝ) ^ n := by
            have := Finset.card_filter_le (Finset.univ : Finset (Fin n → Fin k)) (fun w => w ∉ W)
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
            exact_mod_cast this
          have hB : ((Finset.univ.filter (fun w => w ∉ W)).card : ℝ) * (1 / (k : ℝ) ^ n) ≤ 1 := by
            rw [mul_one_div, div_le_one hD]
            exact hc
          linarith
    linarith
  refine eventually_atTop.2 ⟨⌈2 * (m + 2) / δ⌉₊ + 1, fun n hn => ?_⟩
  have hn' : (2 * (m + 2) / δ : ℝ) < n := by
    have := Nat.le_ceil (2 * (m + 2) / δ : ℝ)
    have : ((⌈2 * (m + 2) / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  rw [div_lt_iff₀ hnpos]
  have h3 : (m + 2 : ℝ) < δ * n / 2 := by
    rw [div_lt_iff₀ hδ] at hn'
    linarith
  have h4 : ε * (n * Real.log k) ≤ δ / 2 * n := by
    have := mul_le_mul_of_nonneg_right hεlog.le hnpos.le
    linarith
  linarith [hbound n]
