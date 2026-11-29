import OMAStatements.S_mo_306296

open Set Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open OMA.S_mo_306296

namespace GaussianCaps

noncomputable section

variable {n m : ℕ}

def diag (a : Fin n → ℝ) : E n →ₗ[ℝ] E n where
  toFun z := WithLp.toLp 2 (fun i => a i * z i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' r x := by ext i; change a i * (r * x i) = r * (a i * x i); ring

theorem diagonal_symm (a : Fin n → ℝ) : (diag a).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  change y i * (a i * x i) = (a i * y i) * x i
  ring

def weight (a : Fin n → ℝ) (x : E n) : ℝ := ∑ i, a i * (x i)^2

theorem diag_inner (a : Fin n → ℝ) (x : E n) : ⟪diag a x,x⟫ = weight a x := by
  rw [PiLp.inner_apply, weight]
  apply sum_congr rfl
  intro i _
  change x i * (a i * x i) = _
  ring

theorem scale_sq (d : Fin n → ℝ) (hp : ∀ i, 0 < d i) (x : E n) :
    ‖scale d x‖^2 = weight d x := by
  rw [EuclideanSpace.real_norm_sq_eq, weight]
  apply sum_congr rfl
  intro i _
  change (Real.sqrt (d i) * x i)^2 = _
  rw [mul_pow, Real.sq_sqrt (hp i).le]

def op (d : Fin n → ℝ) (q : E n) (c : ℝ) : E n →ₗ[ℝ] E n :=
  ((innerSL ℝ (scale d q)).toLinearMap.smulRight (scale d q)) - c^2 • diag d

theorem op_symm (d : Fin n → ℝ) (q : E n) (c : ℝ) : (op d q c).IsSymmetric := by
  intro x y
  change ⟪⟪scale d q,x⟫ • scale d q - c^2 • diag d x,y⟫ =
    ⟪x,⟪scale d q,y⟫ • scale d q - c^2 • diag d y⟫
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    diagonal_symm d x y, real_inner_comm x (scale d q)]
  ring

theorem op_quad (d : Fin n → ℝ) (q x : E n) (c : ℝ) :
    ⟪op d q c x,x⟫ = ⟪q,scale d x⟫^2 - c^2 * weight d x := by
  change ⟪⟪scale d q,x⟫ • scale d q - c^2 • diag d x,x⟫ = _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, diag_inner,
    show ⟪scale d q,x⟫ = ⟪q,scale d x⟫ from diagonal_symm _ _ _]
  ring

theorem spectral_weight {T : E n →ₗ[ℝ] E n} (hT : T.IsSymmetric) (x : E n) :
    ⟪T x,x⟫ = weight (hT.eigenvalues finrank_euclideanSpace_fin)
      ((hT.eigenvectorBasis finrank_euclideanSpace_fin).repr x) := by
  let B := hT.eigenvectorBasis finrank_euclideanSpace_fin
  rw [← B.repr.inner_map_map (T x) x, PiLp.inner_apply, weight]
  apply sum_congr rfl
  intro i _
  change B.repr x i * (B.repr (T x) i) = _
  rw [show B.repr (T x) i = _ from hT.eigenvectorBasis_apply_self_apply _ _ _]
  change B.repr x i * (hT.eigenvalues finrank_euclideanSpace_fin i * B.repr x i) = hT.eigenvalues finrank_euclideanSpace_fin i * (B.repr x i)^2
  ring

theorem constraints {m : ℕ} (j : Fin m) (B : OrthonormalBasis (Fin (m+1)) ℝ (E (m+1)))
    (l : E (m+1) →ₗ[ℝ] ℝ) :
    ∃ x : E (m+1), x ≠ 0 ∧ l x = 0 ∧
      (∀ i, j.succ < i → B.repr x i = 0) ∧ (∀ i, j.rev.succ < i → x i = 0) := by
  let S := ↥(Finset.Ioi j.succ)
  let U := ↥(Finset.Ioi j.rev.succ)
  let F : E (m+1) →ₗ[ℝ] ℝ × (S → ℝ) × (U → ℝ) :=
    l.prod ((LinearMap.pi (fun i : S => (EuclideanSpace.proj i.val).toLinearMap.comp
      B.repr.toLinearEquiv.toLinearMap)).prod (LinearMap.pi (fun i : U =>
      (EuclideanSpace.proj i.val).toLinearMap)))
  have hd : Module.finrank ℝ (ℝ × (S → ℝ) × (U → ℝ)) < Module.finrank ℝ (E (m+1)) := by
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      S, U, Fintype.card_coe, Fin.card_Ioi, Fin.val_succ, Fin.val_rev,
      finrank_euclideanSpace_fin]
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hd)
  change F x = 0 at hx
  exact ⟨x,hne,congrArg Prod.fst hx,
    fun i hi => congrFun (congrArg (fun v => v.2.1) hx) ⟨i, Finset.mem_Ioi.mpr hi⟩,
    fun i hi => congrFun (congrArg (fun v => v.2.2) hx) ⟨i, Finset.mem_Ioi.mpr hi⟩⟩

theorem weight_lower (a : Fin n → ℝ) (ha : Antitone a) (k : Fin n) (x : E n)
    (hz : ∀ i, k < i → x i = 0) : a k * ‖x‖^2 ≤ weight a x := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, weight]
  apply sum_le_sum
  intro i _
  by_cases hi : i ≤ k
  · exact mul_le_mul_of_nonneg_right (ha hi) (sq_nonneg _)
  · simp [hz i (lt_of_not_ge hi)]

theorem weight_upper (d : Fin (m+1) → ℝ) (hd : Antitone d) (x : E (m+1)) :
    weight d x ≤ d 0 * ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, weight]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd (Fin.zero_le i)) (sq_nonneg _)

def bound (d : Fin (m+1) → ℝ) (c : ℝ) : Fin (m+1) → ℝ :=
  Fin.cases ((1-c^2)*d 0) (fun j => -(c^2)*d j.rev.succ)

theorem eigBound (d : Fin (m+1) → ℝ) (hd : Antitone d) (hp : ∀ i, 0 < d i)
    (q : E (m+1)) (hq : ‖q‖ = 1) (c : ℝ) (hc : c^2 ≤ 1) (i : Fin (m+1)) :
    (op_symm d q c).eigenvalues finrank_euclideanSpace_fin i ≤ bound d c i := by
  let T := op d q c
  let hT : T.IsSymmetric := op_symm d q c
  let B := hT.eigenvectorBasis finrank_euclideanSpace_fin
  let a := hT.eigenvalues finrank_euclideanSpace_fin
  refine Fin.cases ?_ (fun j => ?_) i
  · let x := B 0
    have hx : ‖x‖ = 1 := B.orthonormal.1 0
    have he : ⟪T x,x⟫ = a 0 := by
      rw [show T x = a 0 • x from hT.apply_eigenvectorBasis _ _, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hx]; ring
    have hcs := abs_real_inner_le_norm q (scale d x)
    rw [hq, one_mul] at hcs
    have hcs2 := sq_le_sq' (neg_le_of_abs_le hcs) (le_of_abs_le hcs)
    rw [scale_sq d hp] at hcs2
    have hu := weight_upper d hd x
    rw [hx, one_pow, mul_one] at hu
    change a 0 ≤ (1-c^2)*d 0
    rw [← he, op_quad]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]
  · obtain ⟨x,hx,hl,hB,hx'⟩ := constraints j B (innerSL ℝ (scale d q)).toLinearMap
    change ⟪scale d q,x⟫ = 0 at hl
    have hqz : ⟪q,scale d x⟫ = 0 := (diagonal_symm (fun k => Real.sqrt (d k)) q x).symm.trans hl
    have lo := weight_lower a (hT.eigenvalues_antitone _) j.succ (B.repr x) hB
    rw [B.repr.norm_map, ← spectral_weight hT] at lo
    rw [op_quad, hqz, zero_pow (by decide : 2 ≠ 0), zero_sub] at lo
    have hi := weight_lower d hd j.rev.succ x hx'
    change a j.succ ≤ -(c^2) * d j.rev.succ
    apply le_of_mul_le_mul_right (a := ‖x‖^2) _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hi)]


theorem invariant (F : E n ≃ₗᵢ[ℝ] E n) (S : Set (E n)) :
    stdGaussian (E n) (F ⁻¹' S) = stdGaussian (E n) S := by
  calc
    _ = ((stdGaussian _).map F) S := (F.toHomeomorph.measurableEmbedding.map_apply _ _).symm
    _ = _ := by rw [stdGaussian_map]

def positive (d : Fin n → ℝ) (q : E n) (c : ℝ) : Set (E n) :=
  {z | c * ‖scale d z‖ < ⟪q,scale d z⟫}

theorem cap_eq (d : Fin n → ℝ) (q : E n) (hq : ‖q‖ = 1) (b : ℝ) (hb : 0 < b) :
    cap d q b = positive d q (1-b^2/2) := by
  ext z
  let x := scale d z
  change (x ≠ 0 ∧ ‖‖x‖⁻¹ • x - q‖ < b) ↔ (1-b^2/2)*‖x‖ < ⟪q,x⟫
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  rw [and_iff_right hx, ← sq_lt_sq₀ (norm_nonneg _) hb.le, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne',
    real_inner_smul_left, hq, real_inner_comm q x]
  rw [← div_eq_inv_mul]
  constructor <;> intro h
  · have hh : 1-b^2/2 < ⟪q,x⟫/‖x‖ := by linarith
    exact (lt_div_iff₀ hp).mp hh
  · have hh := (lt_div_iff₀ hp).mpr h
    linarith

theorem doubleCap (d : Fin n → ℝ) (hp : ∀ i, 0 < d i) (q : E n) (hq : ‖q‖ = 1)
    (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (he : c = 1-b^2/2) :
    2 * stdGaussian (E n) (cap d q b) =
      stdGaussian (E n) {z | 0 < ⟪op d q c z,z⟫} := by
  let S := positive d q c
  let N := (LinearIsometryEquiv.neg ℝ : E n ≃ₗᵢ[ℝ] E n)
  have hn (z : E n) : scale d (N z) = -scale d z :=
    (diag (fun i => Real.sqrt (d i))).map_neg z
  have negMem (z : E n) : z ∈ N ⁻¹' S ↔ c * ‖scale d z‖ < -⟪q,scale d z⟫ := by
    change c * ‖scale d (N z)‖ < ⟪q,scale d (N z)⟫ ↔ _
    rw [hn, norm_neg, inner_neg_right]
  have hset : {z | 0 < ⟪op d q c z,z⟫} = S ∪ N ⁻¹' S := by
    ext z
    rw [Set.mem_union, negMem]
    change 0 < ⟪op d q c z,z⟫ ↔ c * ‖scale d z‖ < ⟪q,scale d z⟫ ∨ _
    rw [op_quad, ← scale_sq d hp, sub_pos, ← mul_pow, sq_lt_sq, abs_of_nonneg
      (mul_nonneg hc (norm_nonneg _)), lt_abs]
  have hdis : Disjoint S (N ⁻¹' S) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hnz
    change c * ‖scale d z‖ < ⟪q,scale d z⟫ at hz
    have := (negMem z).mp hnz
    linarith [mul_nonneg hc (norm_nonneg (scale d z))]
  have hcont : Continuous (scale d) := (diag (fun i => Real.sqrt (d i))).continuous_of_finiteDimensional
  have hmeas : MeasurableSet S :=
    isOpen_lt (continuous_const.mul hcont.norm) (continuous_const.inner hcont) |>.measurableSet
  rw [hset, measure_union hdis (hmeas.preimage N.continuous.measurable), invariant, cap_eq d q hq b hb,
    ← he, two_mul]

def perm (m : ℕ) : Fin (m+1) ≃ Fin (m+1) where
  toFun := Fin.cases 0 (fun j => j.rev.succ)
  invFun := Fin.cases 0 (fun j => j.rev.succ)
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp

def permute (m : ℕ) : E (m+1) ≃ₗᵢ[ℝ] E (m+1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (perm m)

theorem axisWeight (d : Fin (m+1) → ℝ) (hp : ∀ i, 0 < d i) (c : ℝ) (x : E (m+1)) :
    weight (bound d c) (permute m x) = ⟪op d (EuclideanSpace.single 0 1) c x,x⟫ := by
  have hz : permute m x 0 = x 0 := rfl
  have hs (j : Fin m) : permute m x j.succ = x j.rev.succ := rfl
  rw [op_quad, EuclideanSpace.inner_single_left]
  change weight (bound d c) (permute m x) =
    (1 * (Real.sqrt (d 0) * x 0))^2 - c^2 * weight d x
  simp only [weight, Fin.sum_univ_succ, bound, Fin.cases_zero, Fin.cases_succ, hz, hs, one_mul,
    mul_pow, Real.sq_sqrt (hp 0).le]
  have hrev : (∑ j : Fin m, d j.rev.succ * (x j.rev.succ)^2) =
      ∑ j : Fin m, d j.succ * (x j.succ)^2 :=
    Equiv.sum_comp Fin.revPerm (fun j : Fin m => d j.succ * (x j.succ)^2)
  simp_rw [mul_assoc (-(c^2))]
  rw [← Finset.mul_sum, hrev]
  ring

end
end GaussianCaps

open GaussianCaps

theorem OMA.solution : type_of% @OMA.S_mo_306296.main := by
  intro m d hd hp q hq b hb hb'
  let c := 1-b^2/2
  have hbs : b^2 < 2 := ((sq_lt_sq₀ hb.le (Real.sqrt_nonneg 2)).mpr hb').trans_eq
    (Real.sq_sqrt (by norm_num))
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c^2 ≤ 1 := by
    have : c ≤ 1 := by dsimp [c]; nlinarith [sq_nonneg b]
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (by linarith : 0 ≤ 1+c)]
  let a := (op_symm d q c).eigenvalues finrank_euclideanSpace_fin
  let B := (op_symm d q c).eigenvectorBasis finrank_euclideanSpace_fin
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)).mp
  rw [doubleCap d hp q hq b c hb hc rfl, doubleCap d hp _ (by simp) b c hb hc rfl]
  calc
    _ = stdGaussian _ (B.repr ⁻¹' {z | 0 < weight a z}) := by
      congr 1
      ext z
      exact Iff.of_eq (congrArg (0 < ·) (spectral_weight (op_symm d q c) z))
    _ = _ := invariant B.repr _
    _ ≤ stdGaussian _ {z | 0 < weight (bound d c) z} := by
      apply measure_mono
      intro z hz
      exact lt_of_lt_of_le hz (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (eigBound d hd hp q hq c hc1 i) (sq_nonneg _))
    _ = stdGaussian _ ((permute m) ⁻¹' {z | 0 < weight (bound d c) z}) := (invariant _ _).symm
    _ = _ := by
      congr 1
      ext z
      exact Iff.of_eq (congrArg (0 < ·) (axisWeight d hp c z))

