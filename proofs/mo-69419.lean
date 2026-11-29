import OMAStatements.S_mo_69419

open Filter Topology

/-- Coordinates of an element of ℓ² tend to 0. -/
theorem coord_tendsto_zero (f : lp (fun _ : ℕ => ℝ) 2) : Tendsto (fun i => f i) atTop (𝓝 0) := by
  have hs := (f.prop.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).tendsto_atTop_zero
  have h2 := hs.rpow_const (p := 2⁻¹) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine h2.congr fun i => ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)]

theorem coord_tendsto {F : ℕ → lp (fun _ : ℕ => ℝ) 2} {y : lp (fun _ : ℕ => ℝ) 2}
    (h : Tendsto F atTop (𝓝 y)) (i : ℕ) : Tendsto (fun j => F j i) atTop (𝓝 (y i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h
  have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (F j - y) i
  simpa using this

/-- A bounded Toeplitz operator is compact exactly when its symbol vanishes. If it is compact,
a subsequence of T e_m converges; the limit has zero coordinates since a_k → 0, and the
(m + k)-th coordinate of T e_m is a_k for every m. -/
theorem compact_iff (a : ℕ → ℝ) (T : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2)
    (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ)))) :
    IsCompactOperator T ↔ ∀ k, a k = 0 := by
  constructor
  · intro hc k
    have ha : Tendsto a atTop (𝓝 0) := by
      refine (coord_tendsto_zero (T (lp.single 2 0 1))).congr fun i => ?_
      rw [hT]; simp
    have hK := (isCompactOperator_iff_isCompact_closure_image_closedBall (T : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2) one_pos).1 hc
    have hx : ∀ m, T (lp.single 2 m 1) ∈ closure ((T : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2) '' Metric.closedBall 0 1) := by
      intro m
      refine subset_closure ⟨lp.single 2 m 1, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
      simp
    obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
    have hy : y = 0 := by
      ext i
      refine tendsto_nhds_unique (coord_tendsto hlim i) ?_
      simp only [Function.comp, hT]
      refine ha.comp (tendsto_atTop_atTop.2 fun b => ⟨b + i, fun j hj => ?_⟩)
      have h1 : j ≤ φ j := hφ.id_le j
      omega
    rw [hy] at hlim
    have hn := (continuous_norm.tendsto 0).comp hlim
    rw [norm_zero] at hn
    have hle : ∀ j, |a k| ≤ ‖T (lp.single 2 (φ j) 1)‖ := fun j => by
      have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (T (lp.single 2 (φ j) 1)) (φ j + k)
      rw [hT] at this
      simpa using this
    exact abs_nonpos_iff.1 (ge_of_tendsto' hn hle)
  · intro h0
    have hT0 : T = 0 := by
      ext1 f
      have hs := (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f).mapL T
      have hz : ∀ i, T (lp.single 2 i (f i)) = 0 := fun i => by
        have : lp.single 2 i (f i) = f i • lp.single (E := fun _ : ℕ => ℝ) 2 i 1 := by
          rw [← lp.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul]
        have : T (lp.single 2 i 1) = 0 := by ext j; rw [hT, h0]; rfl
        rw [this, smul_zero]
      simp only [hz] at hs
      simpa using hs.unique hasSum_zero
    rw [hT0]
    exact isCompactOperator_zero
/-- Square summability is not enough: a = (1, 0, 0, ...) gives the identity, which is not
compact because a_0 ≠ 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_69419.main := by
  refine ⟨compact_iff, fun h => ?_⟩
  let a : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  have hs : Summable (fun i => a i ^ 2) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun i hi => by
      simp only [Finset.mem_singleton] at hi
      simp [a, hi]
  have hT : ∀ i j : ℕ, (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) (lp.single 2 j 1) i =
      a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    intro i j
    simp only [ContinuousLinearMap.id_apply, lp.single_apply, Pi.single_apply, a]
    by_cases hij : i = j
    · subst hij; simp
    · have : ((i : ℤ) - (j : ℤ)).natAbs ≠ 0 := by omega
      simp [hij, this]
  have := (compact_iff a _ hT).1 (h a hs _ hT) 0
  simp [a] at this
