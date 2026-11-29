import OMAStatements.S_mo_185925

open MeasureTheory Set Filter

private noncomputable def pulse (a b c : ℝ) : ℝ → ℝ := (Ico a b).indicator (fun _ => c)

private theorem pulseMeas (a b c : ℝ) : Measurable (pulse a b c) :=
  measurable_const.indicator measurableSet_Ico

private theorem pulseInt (a b c l r : ℝ) :
    IntegrableOn (pulse a b c) (Ico l r) := by
  exact (integrableOn_const (C := c) (μ := volume) (s := Ico l r) (by simp)).indicator measurableSet_Ico

private theorem pulseIntegral (a b c l r : ℝ) :
    (∫ x in Ico l r, pulse a b c x) = max (min r b - max l a) 0 * c := by
  unfold pulse
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul]

private noncomputable def wave (x : ℝ) : ℝ :=
  pulse 0 (1/5184) (-1) x + pulse (2848/5184) (2849/5184) (-1) x +
    pulse (33/5184) (544/5184) 1 x + pulse (2849/5184) (2880/5184) 1 x

private theorem waveMeas : Measurable wave :=
  (((pulseMeas _ _ _).add (pulseMeas _ _ _)).add (pulseMeas _ _ _)).add (pulseMeas _ _ _)

private def negativeCell (x : ℝ) : Prop :=
  (0 ≤ x ∧ x < 1/5184) ∨ (2848/5184 ≤ x ∧ x < 2849/5184)

private def positiveCell (x : ℝ) : Prop :=
  (33/5184 ≤ x ∧ x < 544/5184) ∨ (2849/5184 ≤ x ∧ x < 2880/5184)

private theorem waveCases (x : ℝ) :
    (wave x = -1 ∧ negativeCell x) ∨ (wave x = 1 ∧ positiveCell x) ∨ wave x = 0 := by
  simp only [wave, pulse, indicator_apply, mem_Ico, negativeCell, positiveCell]
  split_ifs <;> first | norm_num <;> grind | grind

private theorem waveBound (x : ℝ) : |wave x| ≤ 1 := by
  rcases waveCases x with ⟨h,_⟩ | ⟨h,_⟩ | h <;> norm_num [h]

private noncomputable def sample (x : ℝ) : ℂ := (wave (Int.fract x) : ℂ)

private theorem sampleMeas : Measurable sample :=
  Complex.continuous_ofReal.measurable.comp (waveMeas.comp measurable_fract)

private theorem sampleLp : MemLp sample (ENNReal.ofReal 16) (volume.restrict (Ico (0:ℝ) 1)) := by
  apply MemLp.of_bound sampleMeas.aestronglyMeasurable 1
  exact .of_forall fun x => by simpa [sample, Real.norm_eq_abs] using waveBound (Int.fract x)

private theorem sampleIntegral (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) :
    (∫ x in Ico l r, sample x) =
      ((max (min r (1/5184) - max l 0) 0 * (-1) +
        max (min r (2849/5184) - max l (2848/5184)) 0 * (-1) +
        max (min r (544/5184) - max l (33/5184)) 0 * 1 +
        max (min r (2880/5184) - max l (2849/5184)) 0 * 1 : ℝ) : ℂ) := by
  rw [setIntegral_congr_fun measurableSet_Ico (g := fun x => (wave x : ℂ))
    (fun x hx => by unfold sample; rw [Int.fract_eq_self.mpr ⟨hl.trans hx.1,hx.2.trans_le hr⟩])]
  rw [integral_complex_ofReal]
  congr 1
  unfold wave
  rw [integral_add, integral_add, integral_add] <;>
    first | apply Integrable.add <;> (first | apply Integrable.add <;> apply pulseInt | apply pulseInt)
          | apply pulseInt
          | simp only [pulseIntegral]

private noncomputable def cut (n j : ℕ) : ℝ :=
  if n = 2 then match j with
    | 0 => 0 | 1 => 544/5184 | 2 => 2848/5184 | 3 => 2880/5184 | _ => 1
  else (j : ℝ) / 2^n

private theorem goodCuts (n : ℕ) : cut n 0 = 0 ∧ cut n (2^n) = 1 ∧
    ∀ j : ℕ, j < 2^n → cut n j < cut n (j+1) ∧ cut n (j+1) - cut n j ≤ (2/3:ℝ)^n := by
  by_cases h : n = 2
  · subst n
    refine ⟨by norm_num [cut], by norm_num [cut], ?_⟩
    intro j hj
    norm_num at hj
    interval_cases j <;> norm_num [cut]
  · simp only [cut, if_neg h, Nat.cast_zero, zero_div, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity : (2:ℝ)^n ≠ 0), true_and]
    intro j _
    push_cast
    constructor
    · exact div_lt_div_of_pos_right (by linarith) (by positivity)
    · rw [← sub_div, add_sub_cancel_left]
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private noncomputable def cellAverage (x : ℝ) : ℂ :=
  if x ∈ Ico 0 (544/5184) ∪ Ico (2848/5184) (2880/5184) then (15/16 : ℂ) else 0

private theorem averageMeas : Measurable cellAverage :=
  Measurable.ite (measurableSet_Ico.union measurableSet_Ico) measurable_const measurable_const

private theorem correctAverage (j : ℕ) (hj : j < 2^2) (x : ℝ)
    (hx : x ∈ Ico (cut 2 j) (cut 2 (j+1))) :
    cellAverage x = (cut 2 (j+1) - cut 2 j)⁻¹ • (∫ y in Ico (cut 2 j) (cut 2 (j+1)), sample y) := by
  norm_num at hj
  interval_cases j <;> norm_num [cut] at hx ⊢ <;>
    rw [sampleIntegral _ _ (by norm_num) (by norm_num)] <;>
    unfold cellAverage <;> simp only [mem_union,mem_Ico] at * <;>
    split_ifs <;> first | solve | norm_num [Complex.real_smul] | grind

private noncomputable def exceptionalStart (t : ℝ) : ℝ :=
  (if 32/5184 < |t| then 0 else 2848/5184) + max 0 (-t)

private theorem wrapCases {x t : ℝ} (hx : x ∈ Ico 0 1) (ht : |t| ≤ (2/3:ℝ)^2) :
    Int.fract (x+t) = x+t ∨ Int.fract (x+t) = x+t+1 ∨ Int.fract (x+t) = x+t-1 := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨ht0,ht1⟩ := abs_le.mp ht
  by_cases h0 : x+t < 0
  · right; left
    rw [← Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  by_cases h1 : x+t < 1
  · exact Or.inl (Int.fract_eq_self.mpr ⟨le_of_not_gt h0,h1⟩)
  · right; right
    rw [← Int.fract_sub_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1600000 in
private theorem oppositeHere {x t y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1)
    (ht : |t| ≤ (2/3:ℝ)^2) (hw : y = x+t ∨ y = x+t+1 ∨ y = x+t-1)
    (ho : negativeCell x ∧ positiveCell y ∨ positiveCell x ∧ negativeCell y) :
    x ∈ Ico (exceptionalStart t) (exceptionalStart t + 1/5184) := by
  obtain ⟨h0,h1⟩ := abs_le.mp ht
  simp only [negativeCell, positiveCell] at ho
  unfold exceptionalStart
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith : -t ≤ 0)]
    split_ifs <;> simp only [mem_Ico,add_zero] <;> grind
  · rw [abs_of_nonpos h, max_eq_right (by linarith : 0 ≤ -t)]
    split_ifs <;> simp only [mem_Ico] <;> grind

private theorem differenceBound {x t : ℝ} (hx : x ∈ Ico 0 1) (ht : |t| ≤ (2/3:ℝ)^2) :
    ‖sample (x+t) - sample x‖ ^ (16:ℕ) ≤
      1 + pulse (exceptionalStart t) (exceptionalStart t + 1/5184) (2^16) x := by
  let y := Int.fract (x+t)
  have hy : y ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  change ‖(↑(wave y) : ℂ) - ↑(wave (Int.fract x))‖ ^ 16 ≤ _
  rw [Int.fract_eq_self.mpr hx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hh := oppositeHere hx hy ht (wrapCases hx ht)
  unfold pulse
  rw [indicator_apply]
  split_ifs with he
  · rcases waveCases x with ⟨h,_⟩ | ⟨h,_⟩ | h <;>
      rcases waveCases y with ⟨h',_⟩ | ⟨h',_⟩ | h' <;> norm_num [h,h']
  · rcases waveCases x with ⟨h,hn⟩ | ⟨h,hp⟩ | h <;>
      rcases waveCases y with ⟨h',hn'⟩ | ⟨h',hp'⟩ | h' <;>
      first | solve | norm_num [h,h'] | exact False.elim (he (hh (Or.inl ⟨hn,hp'⟩)))
            | exact False.elim (he (hh (Or.inr ⟨hp,hn'⟩)))

private theorem sampleNorm (x : ℝ) : ‖sample x‖ ≤ 1 := by
  simpa [sample,Real.norm_eq_abs] using waveBound (Int.fract x)

private theorem averageNorm (x : ℝ) : ‖cellAverage x‖ ≤ 1 := by
  unfold cellAverage
  split_ifs <;> norm_num [norm_div]

private theorem momentIntegrable {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, ‖f x‖ ≤ 1) (hg' : ∀ x, ‖g x‖ ≤ 1) :
    IntegrableOn (fun x => ‖f x - g x‖^(16:ℕ)) (Ico (0:ℝ) 1) := by
  apply Integrable.of_bound ((hf.sub hg).norm.pow_const 16).aestronglyMeasurable ((2:ℝ)^16)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith [hf' x,hg' x])

private theorem shiftUpper (t : ℝ) (ht : |t| ≤ (2/3:ℝ)^2) :
    (∫ x in Ico (0:ℝ) 1, ‖sample (x+t) - sample x‖^(16:ℕ)) ≤ 70720/5184 := by
  let a := exceptionalStart t
  have hm := momentIntegrable (sampleMeas.comp (measurable_id.add_const t)) sampleMeas
    (fun x => sampleNorm (x+t)) sampleNorm
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ico (0:ℝ) 1) := integrableOn_const (by simp)
  have hp := pulseInt a (a+1/5184) (2^16) 0 1
  calc
    _ ≤ ∫ x in Ico (0:ℝ) 1, (1 + pulse a (a+1/5184) (2^16) x) :=
      setIntegral_mono_on hm (hc.add hp) measurableSet_Ico (fun x hx => differenceBound hx ht)
    _ ≤ _ := by
      rw [integral_add hc hp, setIntegral_const, Real.volume_real_Ico, smul_eq_mul, pulseIntegral]
      have bound : max (min 1 (a+1/5184) - max 0 a) 0 ≤ 1/5184 := by
        apply max_le
        · linarith [min_le_right (1:ℝ) (a+1/5184), le_max_right (0:ℝ) a]
        · norm_num
      norm_num
      linarith only [bound]

private theorem sample_negative {x : ℝ} (hx : x ∈ Ico 0 1) (hn : negativeCell x) :
    sample x = -1 ∧ cellAverage x = 15/16 := by
  have he : wave x = -1 := by
    simp only [wave,pulse,indicator_apply,mem_Ico]
    unfold negativeCell at hn
    split_ifs <;> first | solve | norm_num | grind
  constructor
  · simp [sample,Int.fract_eq_self.mpr hx,he]
  · unfold cellAverage
    rw [if_pos]
    simp only [mem_union, mem_Ico, negativeCell] at *
    grind

private theorem errorLower :
    2/5184 * (31/16:ℝ)^(16:ℕ) ≤
      ∫ x in Ico (0:ℝ) 1, ‖sample x - cellAverage x‖^(16:ℕ) := by
  let c := (31/16:ℝ)^(16:ℕ)
  have hm := momentIntegrable sampleMeas averageMeas sampleNorm averageNorm
  have h0 := pulseInt 0 (1/5184) c 0 1
  have h1 := pulseInt (2848/5184) (2849/5184) c 0 1
  calc
    _ = ∫ x in Ico (0:ℝ) 1, (pulse 0 (1/5184) c x + pulse (2848/5184) (2849/5184) c x) := by
      rw [integral_add h0 h1, pulseIntegral, pulseIntegral]
      norm_num [c]
    _ ≤ _ := by
      apply setIntegral_mono_on (h0.add h1) hm measurableSet_Ico
      intro x hx
      simp only [Pi.add_apply,pulse,indicator_apply,mem_Ico]
      split_ifs with h h' h'
      · grind
      · obtain ⟨hf,ha⟩ := sample_negative hx (Or.inl h)
        rw [hf,ha]
        norm_num [c, show (-1:ℂ) - 15/16 = -(31/16) by norm_num, norm_div]
      · obtain ⟨hf,ha⟩ := sample_negative hx (Or.inr h')
        rw [hf,ha]
        norm_num [c, show (-1:ℂ) - 15/16 = -(31/16) by norm_num, norm_div]
      · simp only [zero_add]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_185925.main := by
  intro h
  have per : Function.Periodic sample 1 := fun x => by simp [sample, Int.fract_add_one]
  have bad := h 16 sample (2/3) cut (by norm_num) per sampleLp (by norm_num)
    (by norm_num) goodCuts 2 cellAverage correctAverage
  simp only [Real.rpow_ofNat] at bad
  letI : Nonempty {s : ℝ // |s| ≤ (2/3:ℝ)^2} := ⟨⟨0,by norm_num⟩⟩
  have upper : (⨆ t : {s : ℝ // |s| ≤ (2/3:ℝ)^2},
      (∫ x in Ico (0:ℝ) 1, ‖sample (x+(t:ℝ)) - sample x‖^(16:ℕ))^((16:ℝ)⁻¹)) ≤
      (70720/5184:ℝ)^((16:ℝ)⁻¹) :=
    ciSup_le fun t => Real.rpow_le_rpow (by positivity) (shiftUpper t t.property) (by norm_num)
  have lower := Real.rpow_lt_rpow (by norm_num : 0 ≤ (70720/5184:ℝ))
    (lt_of_lt_of_le (by norm_num : (70720/5184:ℝ) < 2/5184*(31/16:ℝ)^(16:ℕ)) errorLower)
    (by norm_num : 0 < (16:ℝ)⁻¹)
  exact (not_lt_of_ge (bad.trans upper)) lower
