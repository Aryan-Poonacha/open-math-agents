import OMAStatements.S_mo_455130

open Set Filter Topology OMA.S_mo_455130
open scoped lp unitInterval

namespace OMA.S_mo_455130.Proof

abbrev X := ℓ²(ℕ,ℝ)
abbrev B := ↥pseudoBoundary

theorem widthNonneg (n : ℕ) : 0 ≤ width n := by unfold width; positivity
theorem widthSum : Summable width := by
  change Summable (fun n : ℕ ↦ 1/((n:ℝ)+1)^2)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))

def w (t : I) (n : ℕ) : ℝ := min 1 (((n:ℝ)+1)*t)
theorem w0 (t : I) (n : ℕ) : 0 ≤ w t n := le_min zero_le_one (mul_nonneg (by positivity) t.2.1)
theorem w1 (t : I) (n : ℕ) : w t n ≤ 1 := min_le_left .. 
theorem atZero (n : ℕ) : w 0 n = 0 := by simp [w]
theorem atOne (n : ℕ) : w 1 n = 1 := by simp [w]
theorem wTail {t : I} (ht : 0 < (t:ℝ)) : ∀ᶠ n : ℕ in atTop, w t n = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(t:ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNr := (div_lt_iff₀ ht).mp hN
  have h' : (N:ℝ) ≤ n := by exact_mod_cast hn
  apply min_eq_left
  nlinarith [mul_le_mul_of_nonneg_right h' ht.le]

def damp (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (x : X) : X :=
  ⟨fun i ↦ u i * x i,(lp.memℓp x).mono' (fun i ↦ by
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans (one_mul _).le)⟩

theorem dampNorm (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (x : X) :
    ‖damp u hu x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  change |u i*x i| ≤ |x i|
  rw [abs_mul]; nlinarith only [mul_le_mul_of_nonneg_right (hu i) (abs_nonneg (x i))]

theorem wu (t : I) (n : ℕ) : |w t n| ≤ 1 := by rw [abs_of_nonneg (w0 t n)]; exact w1 t n
theorem wv (t : I) (n : ℕ) : |1-w t n| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (w1 t n))]; linarith [w0 t n]

noncomputable def mix (a x : X) (t : I) : X :=
  damp (fun i ↦ 1-w t i) (wv t) x + damp (w t) (wu t) a

theorem mixCoord (a x : X) (t : I) (i : ℕ) :
    mix a x t i = (1-w t i)*x i+w t i*a i := rfl

theorem mix0 (a x : X) : mix a x 0 = x := by apply lp.ext; funext i; simp [mixCoord,atZero]
theorem mix1 (a x : X) : mix a x 1 = a := by apply lp.ext; funext i; simp [mixCoord,atOne]

theorem bounds (a x : B) (t : I) (i : ℕ) : 0 ≤ mix a.1 x.1 t i ∧ mix a.1 x.1 t i ≤ width i := by
  rw [mixCoord]
  obtain ⟨a0,a1⟩ := a.2.1 i
  obtain ⟨x0,x1⟩ := x.2.1 i
  have p := w0 t i
  have q := sub_nonneg.mpr (w1 t i)
  constructor
  · exact add_nonneg (mul_nonneg q x0) (mul_nonneg p a0)
  · nlinarith only [mul_le_mul_of_nonneg_left a1 p,mul_le_mul_of_nonneg_left x1 q]

noncomputable def path (a : B) (ha : ∀ᶠ n : ℕ in atTop, a.1 n=0) (t : I) (x : B) : B :=
  ⟨mix a.1 x.1 t, bounds a x t, by
    by_cases e : t=0
    · rw [e,mix0]; exact x.2.2
    obtain ⟨n,hn,hz⟩ := ((wTail (lt_of_le_of_ne t.2.1 (by
      intro eq; apply e; exact Subtype.ext eq.symm))).and ha).exists
    exact ⟨n,Or.inl (by simp [mixCoord,hn,hz])⟩⟩

theorem path0 (a : B) (ha) (x : B) : path a ha 0 x = x := Subtype.ext (mix0 _ _)
theorem path1 (a : B) (ha) (x : B) : path a ha 1 x = a := Subtype.ext (mix1 _ _)

theorem pathCont (a : B) (ha) : Continuous (fun p : I × B ↦ path a ha p.1 p.2) := by
  apply Continuous.subtype_mk
  let f (i : ℕ) (p : I × B) : X := lp.single 2 i (mix a.1 p.2.1 p.1 i)
  have cf (i : ℕ) : Continuous (f i) := by
    apply (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i).continuous.comp
    have ct : Continuous (fun p : I × B ↦ w p.1 i) := by unfold w; fun_prop
    have cx : Continuous (fun p : I × B ↦ p.2.1 i) :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ct).mul cx).add (ct.mul continuous_const)
  have bound (i : ℕ) (p : I × B) : ‖f i p‖ ≤ width i := by
    dsimp only [f]
    rw [lp.norm_single (by norm_num : (0:ENNReal)<2),Real.norm_eq_abs,abs_of_nonneg (bounds a p.2 p.1 i).1]
    exact (bounds a p.2 p.1 i).2
  have c := continuous_tsum (f := f) cf widthSum bound
  exact c.congr (fun p ↦ (lp.hasSum_single (by norm_num) (mix a.1 p.2.1 p.1)).tsum_eq)

theorem pathDist (a : B) (ha) (p x : B) (t : I) :
    dist (path a ha t x) p ≤ dist x p + dist a p := by
  have split : mix a.1 x.1 t - p.1 =
      damp (fun i ↦ 1-w t i) (wv t) (x.1-p.1) + damp (w t) (wu t) (a.1-p.1) := by
    apply lp.ext; funext i
    change (1-w t i)*x.1 i + w t i*a.1 i - p.1 i =
      (1-w t i)*(x.1 i-p.1 i) + w t i*(a.1 i-p.1 i)
    ring
  change dist (mix a.1 x.1 t) p.1 ≤ dist x.1 p.1 + dist a.1 p.1
  simp only [dist_eq_norm]
  rw [split]
  exact (norm_add_le ..).trans (add_le_add (dampNorm ..) (dampNorm ..))

noncomputable def z : B := ⟨0,fun i ↦ ⟨le_rfl,widthNonneg i⟩,0,Or.inl rfl⟩

theorem globalCon : ContractibleSpace B := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have hz : ∀ᶠ n : ℕ in atTop, z.1 n=0 := Eventually.of_forall fun _ ↦ rfl
  exact ⟨z,⟨{toFun := fun p ↦ path z hz p.1 p.2,continuous_toFun := pathCont z hz,
             map_zero_left := path0 z hz,map_one_left := path1 z hz}⟩⟩

theorem approximate (p : B) (ε : ℝ) (he : 0 < ε) :
    ∃ a : B, (∀ᶠ n : ℕ in atTop, a.1 n=0) ∧ dist a p < ε := by
  have cv := (lp.hasSum_single (by norm_num) p.1)
  obtain ⟨F,hF⟩ := (Metric.tendsto_nhds.mp cv ε he).exists
  let v : X := ∑ j ∈ F, lp.single 2 j (p.1 j)
  have coord (n : ℕ) : v n = if n ∈ F then p.1 n else 0 := by
    simp only [v,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_single,Finset.sum_pi_single]
  have tail : ∀ᶠ n : ℕ in atTop, v n=0 := by
    filter_upwards [eventually_gt_atTop (F.sup id)] with n hn
    rw [coord,if_neg]
    exact fun h ↦ hn.not_ge (Finset.le_sup (f := id) h)
  refine ⟨⟨v,fun n ↦ ?_,?_⟩,tail,hF⟩
  · rw [coord]; split
    · exact p.2.1 n
    · exact ⟨le_rfl,widthNonneg n⟩
  · obtain ⟨n,hn⟩ := tail.exists; exact ⟨n,Or.inl hn⟩

theorem localCon : LocallyContractibleSpace B := by
  intro p U hU
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hU
  have half : 0 < ε/2 := by linarith
  let V := Metric.ball p (ε/2)
  have inc : V ⊆ U := (Metric.ball_subset_ball (by linarith : ε/2 ≤ ε)).trans sub
  obtain ⟨a,ha,near⟩ := approximate p (ε/2) half
  have ain : a ∈ U := inc near
  have stays (t : I) (x : V) : path a ha t x.1 ∈ U := by
    apply sub
    have hx : dist x.1 p < ε/2 := x.2
    exact lt_of_le_of_lt (pathDist a ha p x.1 t) (by linarith)
  refine ⟨V,inc,Metric.ball_mem_nhds _ half,⟨a,ain⟩,⟨?_⟩⟩
  exact {toFun := fun q ↦ ⟨path a ha q.1 q.2.1,stays q.1 q.2⟩
         continuous_toFun := ((pathCont a ha).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
         map_zero_left := fun x ↦ Subtype.ext (path0 a ha x.1)
         map_one_left := fun x ↦ Subtype.ext (path1 a ha x.1)}

end OMA.S_mo_455130.Proof

open OMA.S_mo_455130.Proof

theorem OMA.solution : type_of% @OMA.S_mo_455130.main := by exact ⟨globalCon,localCon⟩
