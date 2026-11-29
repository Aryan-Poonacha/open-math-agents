import OMAStatements.S_mo_326838

/-!
Disproof for mo-326838. Let V = c_0, the real sequences tending to zero with the supremum norm.
Let u_m be the indicator of {0, ..., m} and d_n the evaluation at n. Take Y the closed unit ball of
V and X the set of functionals L on V with norm at most 1 and L(u_m) -> 1. The pairing f(L, y) =
L(y) is bilinear and continuous. For L in X the values L(u_m) tend to 1, so inf sup >= 1. For y in
Y the values d_n(y) = y(n) tend to 0, so sup inf <= 0.
-/

open Filter Topology
open scoped ZeroAtInfty

theorem OMA.mo326838_abs_le (y : C₀(ℕ, ℝ)) (n : ℕ) : |y n| ≤ ‖y‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact y.toBCF.norm_coe_le_norm n

/-- The indicator of `{0, ..., m}` as an element of `c₀`. -/
noncomputable def OMA.mo326838_u (m : ℕ) : C₀(ℕ, ℝ) :=
  ⟨⟨fun k => if k ≤ m then 1 else 0, continuous_of_discreteTopology⟩, by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_nhds_of_eventually_eq ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Iic m).subset fun k hk => ?_
    by_contra hne
    exact hk (if_neg hne)⟩

theorem OMA.mo326838_u_apply (m k : ℕ) : OMA.mo326838_u m k = if k ≤ m then 1 else 0 := rfl

theorem OMA.mo326838_u_norm (m : ℕ) : ‖OMA.mo326838_u m‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  show ‖OMA.mo326838_u m k‖ ≤ 1
  rw [OMA.mo326838_u_apply]
  split_ifs <;> simp

/-- Evaluation at `n` as a continuous linear functional on `c₀`. -/
noncomputable def OMA.mo326838_d (n : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => y n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun y => by
        rw [one_mul]
        exact OMA.mo326838_abs_le y n)

theorem OMA.mo326838_d_apply (n : ℕ) (y : C₀(ℕ, ℝ)) : OMA.mo326838_d n y = y n := rfl

theorem OMA.mo326838_d_norm (n : ℕ) : ‖OMA.mo326838_d n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The set of functionals of norm at most one whose values at the `u m` tend to one. -/
def OMA.mo326838_X : Set (C₀(ℕ, ℝ) →L[ℝ] ℝ) :=
  {L | ‖L‖ ≤ 1 ∧ Tendsto (fun m => L (OMA.mo326838_u m)) atTop (𝓝 1)}

theorem OMA.mo326838_d_mem (n : ℕ) : OMA.mo326838_d n ∈ OMA.mo326838_X := by
  refine ⟨OMA.mo326838_d_norm n, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_⟩
  rw [OMA.mo326838_d_apply, OMA.mo326838_u_apply, if_pos hm]

theorem OMA.mo326838_X_convex : Convex ℝ OMA.mo326838_X := by
  intro L1 h1 L2 h2 a b ha hb hab
  refine ⟨?_, ?_⟩
  · calc ‖a • L1 + b • L2‖ ≤ ‖a • L1‖ + ‖b • L2‖ := norm_add_le (a • L1) (b • L2)
      _ ≤ a * ‖L1‖ + b * ‖L2‖ := by
        have e1 := ContinuousLinearMap.opNorm_smul_le a L1
        have e2 := ContinuousLinearMap.opNorm_smul_le b L2
        rw [Real.norm_of_nonneg ha] at e1
        rw [Real.norm_of_nonneg hb] at e2
        exact add_le_add e1 e2
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1 ha) (mul_le_mul_of_nonneg_left h2.1 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · have h := (h1.2.const_mul a).add (h2.2.const_mul b)
    rw [mul_one, mul_one, hab] at h
    exact h

theorem OMA.mo326838_X_closed : IsClosed OMA.mo326838_X := by
  refine isClosed_of_closure_subset fun L hL => ⟨?_, ?_⟩
  · have hsub : OMA.mo326838_X ⊆ Metric.closedBall (0 : C₀(ℕ, ℝ) →L[ℝ] ℝ) 1 := fun L' h' =>
      Metric.mem_closedBall.mpr ((dist_zero_right L').le.trans h'.1)
    have hmem := Metric.mem_closedBall.mp (closure_minimal hsub Metric.isClosed_closedBall hL)
    exact (dist_zero_right L).symm.le.trans hmem
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L', hL', hdist⟩ := (Metric.mem_closure_iff (α := C₀(ℕ, ℝ) →L[ℝ] ℝ)).mp hL (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL'.2 (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm => ?_⟩
    have h1 : dist (L (OMA.mo326838_u m)) (L' (OMA.mo326838_u m)) ≤ dist L L' := by
      have hsubapp : L (OMA.mo326838_u m) - L' (OMA.mo326838_u m) =
          (L - L') (OMA.mo326838_u m) := rfl
      rw [dist_eq_norm (L (OMA.mo326838_u m)) (L' (OMA.mo326838_u m)), dist_eq_norm L L', hsubapp]
      calc ‖(L - L') (OMA.mo326838_u m)‖ ≤ ‖L - L'‖ * ‖OMA.mo326838_u m‖ :=
            (L - L').le_opNorm _
        _ ≤ ‖L - L'‖ * 1 := mul_le_mul_of_nonneg_left (OMA.mo326838_u_norm m) (L - L').opNorm_nonneg
        _ = ‖L - L'‖ := mul_one _
    calc dist (L (OMA.mo326838_u m)) 1
        ≤ dist (L (OMA.mo326838_u m)) (L' (OMA.mo326838_u m)) +
          dist (L' (OMA.mo326838_u m)) 1 := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h1.trans hdist.le) (hN m hm)
      _ = ε := add_halves ε

theorem OMA.mo326838_not_compact {M : Type*} [PseudoMetricSpace M] (s : Set M) (x : ℕ → M)
    (hx : ∀ n, x n ∈ s) (hsep : ∀ i j, i < j → 1 ≤ dist (x i) (x j)) : ¬ IsCompact s := by
  intro hs
  obtain ⟨a, -, φ, hφ, hlim⟩ := hs.tendsto_subseq hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  exact absurd (hsep _ _ (hφ (Nat.lt_succ_self N))) (not_le.mpr h1)

theorem OMA.mo326838_u_sep (i j : ℕ) (hij : i < j) :
    1 ≤ dist (OMA.mo326838_u i) (OMA.mo326838_u j) := by
  have h := OMA.mo326838_abs_le (OMA.mo326838_u i - OMA.mo326838_u j) j
  rw [ZeroAtInftyContinuousMap.sub_apply, OMA.mo326838_u_apply, OMA.mo326838_u_apply,
    if_neg (not_le.mpr hij), if_pos le_rfl] at h
  rw [dist_eq_norm]
  simpa using h

theorem OMA.mo326838_d_sep (i j : ℕ) (hij : i < j) :
    1 ≤ dist (OMA.mo326838_d i) (OMA.mo326838_d j) := by
  have h := (OMA.mo326838_d i - OMA.mo326838_d j).le_opNorm (OMA.mo326838_u i)
  rw [show (OMA.mo326838_d i - OMA.mo326838_d j) (OMA.mo326838_u i) =
    OMA.mo326838_d i (OMA.mo326838_u i) - OMA.mo326838_d j (OMA.mo326838_u i) from rfl,
    OMA.mo326838_d_apply, OMA.mo326838_d_apply,
    OMA.mo326838_u_apply, OMA.mo326838_u_apply, if_pos le_rfl, if_neg (not_le.mpr hij)] at h
  rw [dist_eq_norm (OMA.mo326838_d i) (OMA.mo326838_d j)]
  have h2 : ‖OMA.mo326838_d i - OMA.mo326838_d j‖ * ‖OMA.mo326838_u i‖ ≤
      ‖OMA.mo326838_d i - OMA.mo326838_d j‖ * 1 :=
    mul_le_mul_of_nonneg_left (OMA.mo326838_u_norm i)
      (OMA.mo326838_d i - OMA.mo326838_d j).opNorm_nonneg
  have h3 : ‖(1 : ℝ) - 0‖ = 1 := by simp
  linarith

theorem OMA.mo326838_lower :
    (1 : EReal) ≤ ⨅ L : OMA.mo326838_X, ⨆ y : Metric.closedBall (0 : C₀(ℕ, ℝ)) 1,
      (((L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (y : C₀(ℕ, ℝ)) : ℝ) : EReal) := by
  refine le_iInf fun L => ?_
  have htend : Tendsto (fun m => (((L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (OMA.mo326838_u m) : ℝ) : EReal)) atTop
      (𝓝 ((1 : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto 1).comp L.2.2
  refine le_of_tendsto' htend fun m => ?_
  exact le_iSup (fun y : Metric.closedBall (0 : C₀(ℕ, ℝ)) 1 =>
    (((L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (y : C₀(ℕ, ℝ)) : ℝ) : EReal))
    ⟨OMA.mo326838_u m, mem_closedBall_zero_iff.mpr (OMA.mo326838_u_norm m)⟩

theorem OMA.mo326838_upper :
    (⨆ y : Metric.closedBall (0 : C₀(ℕ, ℝ)) 1, ⨅ L : OMA.mo326838_X,
      (((L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (y : C₀(ℕ, ℝ)) : ℝ) : EReal)) ≤ 0 := by
  refine iSup_le fun y => ?_
  have h0 : Tendsto (fun n => (y : C₀(ℕ, ℝ)) n) atTop (𝓝 0) := by
    have h := zero_at_infty (y : C₀(ℕ, ℝ))
    rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  have htend : Tendsto (fun n => (((y : C₀(ℕ, ℝ)) n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp h0
  refine ge_of_tendsto' htend fun n => ?_
  exact iInf_le (fun L : OMA.mo326838_X =>
    (((L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (y : C₀(ℕ, ℝ)) : ℝ) : EReal))
    ⟨OMA.mo326838_d n, OMA.mo326838_d_mem n⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326838.main) := by
  intro h
  have hXsub : OMA.mo326838_X ⊆ Metric.closedBall (0 : C₀(ℕ, ℝ) →L[ℝ] ℝ) 1 := fun L' h' =>
    Metric.mem_closedBall.mpr ((dist_zero_right L').le.trans h'.1)
  have hc2 : Convex ℝ (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := convex_closedBall 0 1
  have hcl2 : IsClosed (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) := Metric.isClosed_closedBall
  have hb1 : Bornology.IsVonNBounded ℝ OMA.mo326838_X :=
    (NormedSpace.isVonNBounded_closedBall ℝ (C₀(ℕ, ℝ) →L[ℝ] ℝ) 1).subset hXsub
  have hb2 : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) :=
    NormedSpace.isVonNBounded_closedBall ℝ C₀(ℕ, ℝ) 1
  have hn1 : ¬ IsCompact OMA.mo326838_X :=
    OMA.mo326838_not_compact _ OMA.mo326838_d OMA.mo326838_d_mem OMA.mo326838_d_sep
  have hn2 : ¬ IsCompact (Metric.closedBall (0 : C₀(ℕ, ℝ)) 1) :=
    OMA.mo326838_not_compact _ OMA.mo326838_u
      (fun m => mem_closedBall_zero_iff.mpr (OMA.mo326838_u_norm m)) OMA.mo326838_u_sep
  have h' := h (C₀(ℕ, ℝ) →L[ℝ] ℝ) C₀(ℕ, ℝ) OMA.mo326838_X (Metric.closedBall 0 1)
    OMA.mo326838_X_convex hc2 OMA.mo326838_X_closed hcl2 hb1 hb2 hn1 hn2
  have heq := h' (fun L y => (L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (y : C₀(ℕ, ℝ)))
    (fun L => ⟨(L : C₀(ℕ, ℝ) →L[ℝ] ℝ).continuous.comp continuous_subtype_val,
      ⟨{ toFun := fun y => (L : C₀(ℕ, ℝ) →L[ℝ] ℝ) y
         map_add' := fun y₁ y₂ => (L : C₀(ℕ, ℝ) →L[ℝ] ℝ).map_add y₁ y₂
         map_smul' := fun c y => (L : C₀(ℕ, ℝ) →L[ℝ] ℝ).map_smul c y }, fun _ => rfl⟩⟩)
    (fun y => ⟨(ContinuousLinearMap.apply ℝ ℝ (y : C₀(ℕ, ℝ))).continuous.comp
        continuous_subtype_val,
      ⟨{ toFun := fun L => L (y : C₀(ℕ, ℝ))
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }, fun _ => rfl⟩⟩)
  have h1 := OMA.mo326838_lower
  have h2 := OMA.mo326838_upper
  have h3 : (1 : EReal) ≤ 0 := h1.trans (heq.le.trans h2)
  exact absurd h3 (by norm_num)
