import OMAStatements.S_mo_366626

open MeasureTheory AddCircle Finset
open OMA.S_mo_366626

namespace OMA.S_mo_366626.Proof

noncomputable section

abbrev Torus := AddCircle (1 : ℝ)

def moment (p : ℝ) (f : Torus → ℂ) : ℝ := ∫ x, ‖f x‖ ^ p ∂haarAddCircle

def poly {ι : Type} [Fintype ι] (m : ι → ℤ) (a : ι → ℂ) (x : Torus) : ℂ :=
  ∑ i, a i * fourier (m i) x

theorem continuous_poly {ι : Type} [Fintype ι] (m : ι → ℤ) (a : ι → ℂ) :
    Continuous (poly m a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (fourier (m i)).continuous

theorem coeff_poly {ι : Type} [Fintype ι] (m : ι → ℤ) (a : ι → ℂ) (n : ℤ) :
    fourierCoeff (poly m a) n = ∑ i, a i * (if n = m i then 1 else 0) := by
  classical
  have hf : poly m a = ∑ i, (fun x : Torus ↦ a i * fourier (m i) x) := by
    ext x
    simp only [poly, Finset.sum_apply]
  rw [hf, fourierCoeff.sum, Finset.sum_apply]
  · simp only [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  · intro i _
    exact (continuous_const.mul (fourier (m i)).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)

def Bound (p C : ℝ) : Prop :=
  ∀ f : Torus → ℂ, MemLp f (ENNReal.ofReal p) haarAddCircle →
  ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ → ℂ, (∀ n, s n = 1 ∨ s n = -1) →
  pNorm p (fun x ↦ ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ),
      s n * fourierCoeff f n * fourier n x) ≤ C * pNorm p f

-- Recover the signed polynomial using Fourier orthogonality.
theorem moment_bound {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (H : Bound p C)
    {ι : Type} [Fintype ι] {N : ℕ} (hN : 1 ≤ N) (m : ι → ℤ) (hm : Function.Injective m)
    (hmN : ∀ i, m i ∈ Icc (-(N : ℤ)) (N : ℤ)) (a s : ι → ℂ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    moment p (poly m (fun i ↦ s i * a i)) ≤ C ^ p * moment p (poly m a) := by
  classical
  let g := Function.extend m s (fun _ ↦ 1)
  have hg (n : ℤ) : g n = 1 ∨ g n = -1 := by
    by_cases h : ∃ i, m i = n
    · obtain ⟨i,rfl⟩ := h
      simpa [g, hm.extend_apply] using hs i
    · exact Or.inl (Function.extend_apply' _ _ _ h)
  have hf := (continuous_poly m a).memLp_of_hasCompactSupport (μ := haarAddCircle)
      (.of_compactSpace _) (p := ENNReal.ofReal p)
  have h := H _ hf N hN g hg
  have he (x : Torus) : (∑ n ∈ Icc (-(N : ℤ)) (N : ℤ),
      g n * fourierCoeff (poly m a) n * fourier n x) =
      poly m (fun i ↦ s i * a i) x := by
    simp_rw [coeff_poly, mul_sum, sum_mul]
    rw [sum_comm]
    unfold poly
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (m i)]
    · simp [g, hm.extend_apply]
    · intro b _ hbi
      simp [hbi]
    · exact fun hh ↦ (hh (hmN i)).elim
  simp_rw [he] at h
  have nonneg (f : Torus → ℂ) : 0 ≤ moment p f :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  change (moment p _) ^ (1 / p) ≤ C * (moment p _) ^ (1 / p) at h
  have heq (f : Torus → ℂ) : ((moment p f) ^ (1 / p)) ^ p = moment p f := by
    rw [← Real.rpow_mul (nonneg f), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (nonneg _) _) h hp.le
  rwa [Real.mul_rpow hC (Real.rpow_nonneg (nonneg _) _), heq, heq] at hh

def digitPoly (a : Fin 3 → ℂ) := poly (fun j : Fin 3 ↦ (j.val : ℤ)) a

-- Base-three indexing gives every product term a distinct Fourier frequency.
def digitFreq {k : ℕ} (d : Fin k → Fin 3) : ℤ := (finFunctionFinEquiv d).val

def tensor (k : ℕ) (f : Torus → ℂ) (u : Fin k → Torus) (x : Torus) : ℂ :=
  ∏ j, f (u j + (3 ^ j.val : ℕ) • x)

def tensorCoeff {k : ℕ} (a : Fin 3 → ℂ) (u : Fin k → Torus) (d : Fin k → Fin 3) : ℂ :=
  ∏ j, a (d j) * fourier ((d j).val : ℤ) (u j)

theorem fourier_sum_freq {ι : Type} (s : Finset ι) (m : ι → ℤ) (x : Torus) :
    fourier (∑ i ∈ s, m i) x = ∏ i ∈ s, fourier (m i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [sum_insert hj, prod_insert hj, fourier_add, ih]

theorem tensor_expansion {k : ℕ} (a : Fin 3 → ℂ) (u : Fin k → Torus) :
    tensor k (digitPoly a) u = poly digitFreq (tensorCoeff a u) := by
  classical
  funext x
  unfold tensor digitPoly poly
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro d _
  have hfreq : digitFreq d = ∑ j, ((d j).val : ℤ) * (3 ^ j.val : ℕ) := by
    unfold digitFreq
    exact_mod_cast finFunctionFinEquiv_apply d
  rw [hfreq, fourier_sum_freq, tensorCoeff, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [mul_assoc, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]
  congr 2
  simp only [fourier_apply, mul_zsmul, natCast_zsmul]

theorem tensor_integrable {k : ℕ} {f : Torus → ℂ} (hf : Continuous f) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : (Fin k → Torus) × Torus ↦ ‖tensor k f z.1 z.2‖ ^ p)
      ((Measure.pi (fun _ ↦ haarAddCircle)).prod haarAddCircle) := by
  apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr hp)
  apply Continuous.norm
  unfold tensor
  apply continuous_finsetProd
  intro j _
  exact hf.comp (((continuous_apply j).comp continuous_fst).add
    ((continuous_const_smul (3 ^ j.val : ℕ)).comp continuous_snd))

-- Averaging each independent translation factors the moment into k copies.
theorem tensor_average {k : ℕ} {f : Torus → ℂ} (hf : Continuous f) {p : ℝ} (hp : 0 ≤ p) :
    (∫ u : Fin k → Torus, moment p (tensor k f u) ∂Measure.pi (fun _ ↦ haarAddCircle))
      = moment p f ^ k := by
  unfold moment
  rw [integral_integral_swap (tensor_integrable hf hp)]
  have hinner (x : Torus) :
      (∫ u : Fin k → Torus, ‖tensor k f u x‖ ^ p ∂Measure.pi (fun _ ↦ haarAddCircle)) =
      (∫ y, ‖f y‖ ^ p ∂haarAddCircle) ^ k := by
    simp only [tensor, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _) _]
    rw [integral_fintype_prod_eq_prod (fun (j : Fin k) (v : Torus) ↦ ‖f (v + (3 ^ j.val : ℕ) • x)‖ ^ p)]
    simp only [integral_add_right_eq_self (fun y ↦ ‖f y‖ ^ p), prod_const, card_univ, Fintype.card_fin]
  simp_rw [hinner]
  simp

theorem amplify {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (H : Bound p C)
    (a s : Fin 3 → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    moment p (digitPoly (fun i ↦ s i * a i)) ^ k ≤ C ^ p * moment p (digitPoly a) ^ k := by
  let b := fun i ↦ s i * a i
  have bound (u : Fin k → Torus) :
      moment p (tensor k (digitPoly b) u) ≤ C ^ p * moment p (tensor k (digitPoly a) u) := by
    rw [tensor_expansion, tensor_expansion]
    let sg := fun d : Fin k → Fin 3 ↦ ∏ j, s (d j)
    have hs' (d) : sg d = 1 ∨ sg d = -1 := by
      apply prod_induction _ (fun z : ℂ ↦ z = 1 ∨ z = -1) _ (Or.inl rfl) (fun j _ ↦ hs (d j))
      rintro _ _ (rfl|rfl) (rfl|rfl) <;> norm_num
    have hb : tensorCoeff b u = fun d ↦ sg d * tensorCoeff a u d := by
      funext d
      simp only [tensorCoeff, sg, b, ← prod_mul_distrib, mul_assoc]
    rw [hb]
    apply moment_bound hp hC H (N := 3 ^ k) (Nat.one_le_pow _ _ (by decide)) _ _ _ _ sg hs'
    · intro d e h
      unfold digitFreq at h
      exact finFunctionFinEquiv.injective (Fin.ext (by exact_mod_cast h : (finFunctionFinEquiv d).val = _))
    · intro d
      have hl := (finFunctionFinEquiv d).isLt
      simp only [mem_Icc, digitFreq]
      constructor <;> omega
  change moment p (digitPoly b) ^ k ≤ _
  rw [← tensor_average (k := k) (f := digitPoly b) (continuous_poly _ b) hp.le,
    ← tensor_average (k := k) (f := digitPoly a) (continuous_poly _ a) hp.le, ← integral_const_mul]
  exact integral_mono (tensor_integrable (f := digitPoly b) (continuous_poly _ b) hp.le).integral_prod_left
    ((tensor_integrable (f := digitPoly a) (continuous_poly _ a) hp.le).integral_prod_left.const_mul _) bound

def signs : Fin 3 → ℂ := ![1, 1, -1]

-- A uniform bound on every tensor power forces equality of base moments.
theorem base_moments {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (H : Bound p C) :
    moment p (digitPoly (fun _ ↦ 1)) = moment p (digitPoly signs) := by
  have hs (i : Fin 3) : signs i = 1 ∨ signs i = -1 := by fin_cases i <;> simp [signs]
  have shrink {v w : ℝ} (hw : 0 ≤ w) (h : ∀ k : ℕ, v ^ k ≤ C ^ p * w ^ k) : v ≤ w := by
    by_contra! hv
    rcases hw.eq_or_lt with he|hw
    · have hn : v ≤ 0 := by simpa [← he] using h 1
      linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C ^ p) ((one_lt_div hw).2 hv)
    rw [div_pow, lt_div_iff₀ (pow_pos hw _)] at hk
    exact (h k).not_gt hk
  have hn (f : Torus → ℂ) : 0 ≤ moment p f := integral_nonneg (fun _ ↦ by positivity)
  apply le_antisymm (shrink (hn _) fun k ↦ ?_) (shrink (hn _) fun k ↦ ?_)
  · have hid : (fun i ↦ signs i * signs i) = (fun _ : Fin 3 ↦ (1 : ℂ)) := by
      funext i
      rcases hs i with h|h <;> simp [h]
    simpa only [hid] using amplify hp hC H signs signs hs k
  · simpa only [mul_one] using amplify hp hC H (fun _ ↦ 1) signs hs k

def z (x : Torus) : ℂ := fourier 1 x

theorem z_unit (x : Torus) : ‖z x‖ = 1 := Circle.norm_coe _

theorem quarter_turn (x : Torus) :
    z (x + ((1 / 4 : ℝ) : Torus)) = z x * Complex.I := by
  have h : z ((1 / 4 : ℝ) : Torus) = Complex.I := by
    rw [z, fourier_coe_apply]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  simpa [z, fourier_one, toCircle_add] using congrArg (fun w ↦ z x * w) h

theorem half_turn (x : Torus) : z (x + ((1/2 : ℝ) : Torus)) = -z x := by
  simpa [z, -fourier_apply] using
    fourier_add_half_inv_index (n := 1) (by decide) (by norm_num : (0 : ℝ) < 1) x

theorem norm_forms (x : Torus) :
    ‖digitPoly (fun _ ↦ 1) x‖ ^ 2 = (1 + 2 * (z x).re) ^ 2 ∧
    ‖digitPoly signs x‖ ^ 2 = 1 + (2 * (z x).im) ^ 2 := by
  have htwo : fourier (2 : ℤ) x = z x * z x := fourier_add (m := 1) (n := 1)
  have hz : z x * (starRingEnd ℂ) (z x) = 1 := by rw [Complex.mul_conj', z_unit]; norm_num
  have ha : digitPoly (fun _ ↦ 1) x = z x * (1 + (starRingEnd ℂ) (z x) + z x) := by
    simp [digitPoly, poly, Fin.sum_univ_three, -fourier_apply, fourier_zero, htwo, show fourier 1 x = z x from rfl]
    linear_combination -hz
  have hb : digitPoly signs x = z x * (1 + (starRingEnd ℂ) (z x) - z x) := by
    simp [digitPoly, poly, signs, Fin.sum_univ_three, -fourier_apply, fourier_zero, htwo, show fourier 1 x = z x from rfl]
    linear_combination -hz
  rw [ha, hb, norm_mul, norm_mul, z_unit, one_mul, one_mul, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  constructor <;> ring

def upper (x : Torus) : ℝ := (1 + 2 * (z x).re) ^ 2
def lower (x : Torus) : ℝ := (1 - 2 * (z x).re) ^ 2
def middle (x : Torus) : ℝ := 1 + (2 * (z x).re) ^ 2

-- The two squared norms differ at the identity, so strict Jensen survives integration.
theorem jensen_strict (F : ℝ → ℝ) (hF : Continuous F)
    (hconv : StrictConvexOn ℝ (Set.Ici 0) F) :
    2 * (∫ x, F (middle x) ∂haarAddCircle) <
      (∫ x, F (upper x) ∂haarAddCircle) + ∫ x, F (lower x) ∂haarAddCircle := by
  have hz : Continuous z := (fourier 1).continuous
  have hu : Continuous upper := by unfold upper; fun_prop
  have hl : Continuous lower := by unfold lower; fun_prop
  have hm : Continuous middle := by unfold middle; fun_prop
  have havg (x : Torus) :
      (1/2 : ℝ) • upper x + (1/2 : ℝ) • lower x = middle x := by
    simp only [upper, lower, middle, smul_eq_mul]
    ring
  have hu0 (x : Torus) : upper x ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (1 + 2 * (z x).re) ^ 2
    positivity
  have hl0 (x : Torus) : lower x ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ (1 - 2 * (z x).re) ^ 2
    positivity
  let g (x : Torus) := F (upper x) + F (lower x) - 2 * F (middle x)
  have hg : Continuous g := ((hF.comp hu).add (hF.comp hl)).sub (continuous_const.mul (hF.comp hm))
  have hpos : 0 < ∫ x, g x ∂haarAddCircle := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Torus)) hg
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    · intro x
      have h := hconv.convexOn.2 (hu0 x) (hl0 x) 
          (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
      rw [havg] at h
      simp only [smul_eq_mul] at h
      change 0 ≤ F _ + F _ - 2 * F _
      linarith
    · have hne : upper 0 ≠ lower 0 := by norm_num [upper, lower, z, fourier_eval_zero, -fourier_apply]
      have h := hconv.2 (hu0 0) (hl0 0) hne 
          (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
      rw [havg] at h
      simp only [smul_eq_mul] at h
      dsimp [g]
      linarith
  have hUi := (hF.comp hu).integrable_of_hasCompactSupport (μ := haarAddCircle) (.of_compactSpace _)
  have hLi := (hF.comp hl).integrable_of_hasCompactSupport (μ := haarAddCircle) (.of_compactSpace _)
  have hMi := (hF.comp hm).integrable_of_hasCompactSupport (μ := haarAddCircle) (.of_compactSpace _)
  unfold g at hpos
  rw [integral_sub (f := fun x ↦ F (upper x) + F (lower x)) (g := fun x ↦ 2 * F (middle x)) (hUi.add hLi) (hMi.const_mul 2), integral_add (f := fun x ↦ F (upper x)) (g := fun x ↦ F (lower x)) hUi hLi, integral_const_mul] at hpos
  linarith

theorem transformed_moments {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (H : Bound p C) :
    let q := p / 2
    (∫ x, upper x ^ q ∂haarAddCircle) = (∫ x, middle x ^ q ∂haarAddCircle) ∧
    (∫ x, lower x ^ q ∂haarAddCircle) = (∫ x, middle x ^ q ∂haarAddCircle) := by
  let q := p / 2
  have raise (v : ℂ) : ‖v‖ ^ p = (‖v‖ ^ 2) ^ q := by
    rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [q]
    ring
  have hU (x) : ‖digitPoly (fun _ ↦ 1) x‖ ^ p = upper x ^ q := by
    rw [raise, (norm_forms x).1, upper]
  have hM (x : Torus) :
      ‖digitPoly signs (x + ((1/4 : ℝ) : Torus))‖ ^ p = middle x ^ q := by
    rw [raise, (norm_forms _).2, quarter_turn, middle]
    simp
  have hL (x : Torus) : upper (x + ((1/2 : ℝ) : Torus)) ^ q = lower x ^ q := by
    rw [upper, half_turn, lower, Complex.neg_re]
    congr 2
    ring
  have h := base_moments hp hC H
  unfold moment at h
  rw [← integral_add_right_eq_self (fun y ↦ ‖digitPoly signs y‖ ^ p) ((1/4 : ℝ) : Torus)] at h
  simp_rw [hU, hM] at h
  refine ⟨h, ?_⟩
  rw [← h, ← integral_add_right_eq_self (fun y ↦ upper y ^ q) ((1/2 : ℝ) : Torus)]
  simp_rw [hL]
  rfl

end

end OMA.S_mo_366626.Proof

open OMA.S_mo_366626.Proof

theorem OMA.solution : type_of% @OMA.S_mo_366626.main := by
  intro p hp ⟨C, hC, H⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨hu, hl⟩ := transformed_moments hp0 hC H
  have hc := Real.continuous_rpow_const (q := p/2) (by positivity)
  rcases lt_trichotomy (p/2) 1 with lt|eq|gt
  · have h := jensen_strict (fun x ↦ -(x ^ (p/2))) hc.neg
      (Real.strictConcaveOn_rpow (by positivity) lt).neg
    simp only [integral_neg, hu, hl] at h
    linarith
  · linarith
  · have h := jensen_strict _ hc (strictConvexOn_rpow gt)
    rw [hu, hl] at h
    linarith
