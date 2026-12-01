import OMAStatements.S_mo_270389
/-!
Ayan (2017-05-22) gives the negative answer and the elliptic-point argument
in the question on MathOverflow. Only the Lean formalization of this argument
is this submission's own.
-/

open Filter Asymptotics
open scoped Topology RealInnerProductSpace

namespace FlatSurface

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable abbrev D (F : Plane → Space) := fderiv ℝ F
noncomputable abbrev H (F : Plane → Space) := fderiv ℝ (D F)

theorem bilinear_zero_rule {X Y Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : Y →L[ℝ] Z →L[ℝ] V)
    {a : X → Y} {b : X → Z} {a' : X →L[ℝ] Y} {q : X}
    (ha : HasFDerivAt a a' q) (hzero : a q = 0) (hb : ContinuousAt b q) :
    HasFDerivAt (fun x => B (a x) (b x)) ((B.flip (b q)).comp a') q := by
  have hrem : HasFDerivAt (fun x => B (a x) (b x - b q)) (0 : X →L[ℝ] V) q := by
    apply HasFDerivAt.of_isLittleO
    simp only [sub_self, map_zero, sub_zero, zero_apply]
    apply B.isBoundedBilinearMap.isBigO_comp.trans_isLittleO
    have hA : a =O[𝓝 q] (fun x => x - q) := by simpa [hzero] using ha.isBigO_sub
    have hB : (fun x => b x - b q) =o[𝓝 q] (fun _ => (1:ℝ)) :=
      (isLittleO_one_iff _).mpr (tendsto_sub_nhds_zero_iff.mpr hb)
    apply isLittleO_norm_right.mp
    simpa using hA.norm_norm.mul_isLittleO hB.norm_left
  have h := ((B.flip (b q)).hasFDerivAt.comp q ha).add hrem
  rw [add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with x
  change B (a x) (b x) = B (a x) (b q) + B (a x) (b x - b q)
  rw [map_sub, add_sub_cancel]

theorem deriv_D {F : Plane → Space} (hF : ContDiff ℝ 2 F) (x : Plane) :
    HasFDerivAt (D F) (H F x) x :=
  ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt

noncomputable abbrev col (F : Plane → Space) (u : Plane) (x : Plane) := D F x u
noncomputable abbrev dcol (F : Plane → Space) (u : Plane) (x : Plane) :=
  (ContinuousLinearMap.apply ℝ Space u).comp (H F x)

theorem deriv_col {F : Plane → Space} (hF : ContDiff ℝ 2 F) (u x : Plane) :
    HasFDerivAt (col F u) (dcol F u x) x :=
  (ContinuousLinearMap.apply ℝ Space u).hasFDerivAt.comp x (deriv_D hF x)

theorem symm_H {F : Plane → Space} (hF : ContDiff ℝ 2 F) (q a b : Plane) :
    H F q a b = H F q b a :=
  second_derivative_symmetric (fun x => (hF.differentiable (by norm_num) x).hasFDerivAt)
    (deriv_D hF q) a b

theorem perp_H {F : Plane → Space} (hF : ContDiff ℝ 2 F)
    (hI : ∀ x v, ‖D F x v‖ = ‖v‖) (q a b c : Plane) :
    ⟪D F q c, H F q a b⟫ = 0 := by
  have metric (x u v : Plane) : ⟪D F x u, D F x v⟫ = ⟪u,v⟫ := by
    let A : Plane →ₗᵢ[ℝ] Space := ⟨(D F x).toLinearMap, hI x⟩
    exact A.inner_map_map u v
  have skew (z u v : Plane) : ⟪D F q u, H F q z v⟫ + ⟪D F q v, H F q z u⟫ = 0 := by
    have h := (deriv_col hF u q).inner ℝ (deriv_col hF v q)
    have hc : (fun x => ⟪col F u x, col F v x⟫) = fun _ => ⟪u,v⟫ := funext (fun x => metric x u v)
    rw [hc] at h
    have eq := congrArg (fun A : Plane →L[ℝ] ℝ => A z) (h.unique (hasFDerivAt_const _ q))
    change ⟪D F q u, H F q z v⟫ + ⟪H F q z u, D F q v⟫ = 0 at eq
    rwa [real_inner_comm (D F q v) (H F q z u)] at eq
  have h₁ := skew a b c
  have h₂ := skew b c a
  have h₃ := skew c a b
  rw [symm_H hF q b a] at h₂
  rw [symm_H hF q c a, symm_H hF q c b] at h₃
  linarith

theorem gauss {F : Plane → Space} (hF : ContDiff ℝ 2 F) (hI : ∀ x v, ‖D F x v‖ = ‖v‖)
    (q u v : Plane) : ⟪H F q u u, H F q v v⟫ = ⟪H F q u v, H F q u v⟫ := by
  let B : Space →L[ℝ] (Plane →L[ℝ] Space) →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ Plane Space ℝ).comp (innerSL ℝ)
  let A (x : Plane) := col F v q - col F v x
  let C (x : Plane) := dcol F u x
  have hc (x : Plane) : HasFDerivAt (fun t => ⟪col F v q, col F u t⟫) (B (A x) (C x)) x := by
    have h := (innerSL ℝ (col F v q)).hasFDerivAt.comp x (deriv_col hF u x)
    suffices eq : B (A x) (C x) = (innerSL ℝ (col F v q)).comp (dcol F u x) by
      rw [eq]
      exact h
    apply ContinuousLinearMap.ext
    intro w
    change ⟪D F q v - D F x v, H F x w u⟫ = ⟪D F q v, H F x w u⟫
    rw [inner_sub_left, perp_H hF hI, sub_zero]
  have hcont : ContinuousAt C q := by
    have hh := (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    exact ((ContinuousLinearMap.compL ℝ Plane (Plane →L[ℝ] Space) Space
      (ContinuousLinearMap.apply ℝ Space u)).continuous.continuousAt.comp hh.continuousAt)
  have hh := bilinear_zero_rule B (a := A) (b := C) ((deriv_col hF v q).const_sub (col F v q))
    (sub_self _) hcont
  have eq := second_derivative_symmetric hc hh u v
  change ⟪-(H F q u v), H F q v u⟫ = ⟪-(H F q v v), H F q u u⟫ at eq
  rw [← symm_H hF q u v] at eq
  simpa [real_inner_comm (H F q v v)] using eq.symm

theorem null_dir {F : Plane → Space} (hF : ContDiff ℝ 2 F) (hI : ∀ x v, ‖D F x v‖ = ‖v‖)
    (q : Plane) : ∃ z : Plane, z ≠ 0 ∧ H F q z z = 0 := by
  let N := (D F q).toLinearMap.rangeᗮ
  have hd : Module.finrank ℝ N = 1 := by
    let A : Plane →ₗᵢ[ℝ] Space := ⟨(D F q).toLinearMap, hI q⟩
    have h := (D F q).toLinearMap.range.finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj A.injective] at h
    change Module.finrank ℝ Plane + Module.finrank ℝ N = Module.finrank ℝ Space at h
    simp only [finrank_euclideanSpace_fin] at h
    omega
  have nor (a b : Plane) : H F q a b ∈ N := by
    intro y hy
    obtain ⟨v, rfl⟩ := hy
    exact perp_H hF hI q a b v
  let u : Plane := PiLp.single 2 0 1
  let v : Plane := PiLp.single 2 1 1
  by_cases h : H F q u u = 0
  · refine ⟨u, ?_, h⟩
    intro he
    have := congrArg (fun p : Plane => p 0) he
    simp [u, PiLp.single_apply] at this
  let A : N := ⟨_, nor u u⟩
  have hn : A ≠ 0 := fun e => h (congrArg Subtype.val e)
  obtain ⟨c, hc'⟩ := exists_smul_eq_of_finrank_eq_one hd hn (⟨_, nor u v⟩ : N)
  obtain ⟨d, hd'⟩ := exists_smul_eq_of_finrank_eq_one hd hn (⟨_, nor v v⟩ : N)
  have hc : c • H F q u u = H F q u v := congrArg Subtype.val hc'
  have hdv : d • H F q u u = H F q v v := congrArg Subtype.val hd'
  have hg := gauss hF hI q u v
  rw [← hdv, ← hc, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at hg
  have hn' : 0 < ⟪H F q u u, H F q u u⟫ := real_inner_self_pos.mpr h
  have hdc : d = c * c := by
    apply mul_right_cancel₀ hn'.ne'
    linarith only [hg]
  refine ⟨v - c • u, ?_, ?_⟩
  · intro he
    have := congrArg (fun p : Plane => p 1) he
    simp [v, u, PiLp.single_apply] at this
  · simp only [map_sub, map_smul, sub_apply, smul_apply,
      ← symm_H hF q u v, ← hc, ← hdv, hdc, smul_smul]
    module

theorem global_max {F : Plane → Space} (hF : Continuous F) (L : Plane ≃L[ℝ] Plane)
    (hp : ∀ x y : Plane, F x = F y ↔ ∀ i : Fin 2, ∃ k : ℤ, (L.symm (x-y)) i = (k : ℝ)) :
    ∃ q, ∀ x, ‖F x‖ ^ 2 ≤ ‖F q‖ ^ 2 := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let K : Set (Fin 2 → ℝ) := Set.Icc 0 1
  let g (v : Fin 2 → ℝ) := ‖F (L (e.symm v))‖ ^ 2
  have hc : Continuous g := (((hF.comp L.continuous).comp e.symm.continuous).norm).pow 2
  obtain ⟨v, _, hv⟩ := (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by intro i; norm_num)) hc.continuousOn
  refine ⟨L (e.symm v), fun x => ?_⟩
  let b (i : Fin 2) := Int.fract ((L.symm x) i)
  have hb : b ∈ K := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  have he : F x = F (L (e.symm b)) := (hp ..).mpr (fun i => by
    refine ⟨⌊(L.symm x) i⌋, ?_⟩
    rw [map_sub, L.symm_apply_apply]
    change (L.symm x) i - Int.fract ((L.symm x) i) = _
    rw [Int.fract, sub_sub_cancel])
  rw [he]
  exact hv hb

theorem contradiction_at_max {F : Plane → Space} (hF : ContDiff ℝ 2 F)
    (hI : ∀ x v, ‖D F x v‖ = ‖v‖) {q : Plane} (hq : ∀ x, ‖F x‖ ^ 2 ≤ ‖F q‖ ^ 2) :
    False := by
  obtain ⟨v, hv, hz⟩ := null_dir hF hI q
  let line (t : ℝ) := q + t • v
  have dl (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using (((hasDerivAt_id t).smul_const v).const_add q)
  let f (t : ℝ) := F (line t)
  let fp (t : ℝ) := D F (line t) v
  have df (t : ℝ) : HasDerivAt f (fp t) t :=
    ((hF.differentiable (by norm_num) (line t)).hasFDerivAt).comp_hasDerivAt t (dl t)
  have dp : HasDerivAt fp 0 0 := by
    have h : HasDerivAt fp (dcol F v (line 0) v) 0 :=
      (deriv_col hF v (line 0)).comp_hasDerivAt 0 (dl 0)
    have eq : dcol F v (line 0) v = 0 := by simpa [dcol, line] using hz
    rwa [eq] at h
  let g (t : ℝ) := ⟪f t, f t⟫
  have dg (t : ℝ) : HasDerivAt g (2 * ⟪f t, fp t⟫) t := by
    simpa [g, real_inner_comm (fp t), two_mul] using (df t).inner ℝ (df t)
  have dg' : deriv g = fun t => 2 * ⟪f t, fp t⟫ := funext (fun t => (dg t).deriv)
  have hpos : 0 < deriv (deriv g) 0 := by
    rw [dg', (((df 0).inner ℝ dp).const_mul 2).deriv]
    simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
    change 0 < 2 * ‖D F (line 0) v‖ ^ 2
    rw [hI]
    positivity
  have maximum (t : ℝ) : g t ≤ g 0 := by
    simpa [g, f, line, real_inner_self_eq_norm_sq] using hq (line t)
  have hm : IsLocalMax g 0 := Eventually.of_forall maximum
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hm.deriv_eq_zero (dg 0).continuousAt
  have locally : g =ᶠ[𝓝 0] (fun _ => g 0) := by
    filter_upwards [show ∀ᶠ t in 𝓝 (0:ℝ), g 0 ≤ g t from hmin] with t ht
    exact (maximum t).antisymm ht
  have hz' := locally.deriv.deriv.eq_of_nhds
  simp at hz'
  linarith

end FlatSurface

theorem OMA.solution : type_of% @OMA.S_mo_270389.main := by
  rintro L ⟨F, hF, hp, hI⟩
  obtain ⟨q,hq⟩ := FlatSurface.global_max hF.continuous L hp
  exact FlatSurface.contradiction_at_max hF hI hq
