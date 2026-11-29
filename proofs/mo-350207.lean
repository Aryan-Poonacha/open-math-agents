import OMAStatements.S_mo_350207

open ContinuousLinearMap Filter
open scoped InnerProduct Topology

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private noncomputable def defect (A : K →L[ℂ] H) : K →L[ℂ] K := 1 - A.adjoint.comp A

private theorem energy {A : K →L[ℂ] H} (hA : ‖A‖ ≤ 1) (u : K) :
    ‖defect A u‖ ^ 2 + ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  change ‖u - A.adjoint (A u)‖^2 + _ ≤ _
  rw [@norm_sub_sq ℂ]
  have hinner := A.apply_norm_sq_eq_inner_adjoint_right u
  have hn : ‖A.adjoint (A u)‖ ≤ ‖A u‖ := by
    have := (A.adjoint).le_opNorm (A u)
    rw [LinearIsometryEquiv.norm_map] at this
    exact this.trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg (A u)))
  change ‖A u‖^2 = RCLike.re (inner ℂ u (A.adjoint (A u))) at hinner
  nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hn]

private theorem shrinks {A : K →L[ℂ] H} (hA : ‖A‖ ≤ 1) (u : K) :
    ‖A (defect A u)‖ ≤ ‖A u‖ := by
  have hid : A (defect A u) = defect A.adjoint (A u) := by
    simp [defect,adjoint_adjoint]
  rw [hid]
  have hh := energy (A := A.adjoint) (by simpa using hA) (A u)
  nlinarith [sq_nonneg ‖A.adjoint (A u)‖,norm_nonneg (defect A.adjoint (A u)),norm_nonneg (A u)]

private theorem iteratedEnergy {A : K →L[ℂ] H} (hA : ‖A‖ ≤ 1) (u : K) (n : ℕ) :
    (n:ℝ)*‖A ((defect A ^ n) u)‖^2 + ‖(defect A ^ n) u‖^2 ≤ ‖u‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w := (defect A ^ n) u
    have hle := shrinks hA w
    have he := energy hA w
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have hn := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)
    simp only [pow_succ' (defect A) n,Nat.cast_succ]
    change (↑n+1)*‖A (defect A w)‖^2 + ‖defect A w‖^2 ≤ ‖u‖^2
    change (n:ℝ)*‖A w‖^2 + ‖w‖^2 ≤ ‖u‖^2 at ih
    linarith

private theorem vanishingDefect {A : K →L[ℂ] H} (hA : ‖A‖ ≤ 1) :
    Tendsto (fun n : ℕ => A.comp (defect A ^ (n+1))) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => Real.sqrt (1/((n:ℝ)+1)))
  · intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have he := iteratedEnergy hA u (n+1)
    rw [Nat.cast_succ] at he
    change ‖A ((defect A ^ (n+1)) u)‖^2 ≤ _
    rw [one_div,inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg ‖(defect A ^ (n+1)) u‖]
  · simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem defectApprox {D : NonUnitalStarSubalgebra ℂ (K →L[ℂ] K)}
    (hD : IsClosed (D : Set (K →L[ℂ] K))) (v : H →L[ℂ] K) (A : K →L[ℂ] H) (hA : ‖A‖ ≤ 1)
    (ha : A.adjoint.comp A ∈ D) (hta : (v.comp A) * (A.adjoint.comp A) ∈ D) :
    v.comp A ∈ D := by
  let T := v.comp A
  let a := A.adjoint.comp A
  have hmem (n : ℕ) : T - T * (defect A)^n ∈ D := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : T - T * (defect A)^(n+1) =
          (T - T * (defect A)^n) - (T - T * (defect A)^n)*a + T*a := by
        rw [pow_succ]
        change T - T*((defect A)^n*(1-a)) = _
        noncomm_ring
      rw [he]
      exact D.add_mem (D.sub_mem ih (D.mul_mem ih ha)) hta
  have hlim : Tendsto (fun n : ℕ => T*(defect A)^(n+1)) atTop (𝓝 0) := by
    have hh := (ContinuousLinearMap.compL ℂ K H K v).continuous.continuousAt.tendsto.comp (vanishingDefect hA)
    rw [map_zero] at hh
    convert hh using 1
    funext n
    ext u
    rfl
  have hh := (tendsto_const_nhds (x := T)).sub hlim
  rw [sub_zero] at hh
  exact hD.mem_of_tendsto hh (.of_forall (fun n => hmem (n+1)))

theorem OMA.solution : type_of% @OMA.S_mo_350207.main := by
  intro H K _ _ _ _ _ _ V I _ _ hI _ hL D hD hin v hv i hi
  let c : ℝ := 1+‖i‖
  have hc : 0 < c := by dsimp [c]; positivity
  let b := ((c⁻¹:ℝ):ℂ) • i
  have hb : b ∈ I := I.smul_mem _ hi
  have hn : ‖b.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    change ‖((c⁻¹:ℝ):ℂ) • i‖ ≤ 1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,
      div_le_iff₀ hc]
    dsimp [c]
    linarith
  have ha : b.adjoint.adjoint.comp b.adjoint ∈ D := by simpa using hin b hb b hb
  have hta : (v.comp b.adjoint) * (b.adjoint.adjoint.comp b.adjoint) ∈ D := by
    rw [adjoint_adjoint]
    exact hin _ (hL v hv b (hI hb) b hb) b hb
  have hx := D.smul_mem (c:ℂ) (defectApprox hD v b.adjoint hn ha hta)
  have he : (c:ℂ) • (v.comp b.adjoint) = v.comp i.adjoint := by
    dsimp only [b]
    rw [map_smulₛₗ]
    simp only [Complex.conj_ofReal,ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,smul_smul,← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_smul]
  rwa [he] at hx
