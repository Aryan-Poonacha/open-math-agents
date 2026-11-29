import OMAStatements.S_mo_401148

open Real MeasureTheory

theorem OMA.glue (g h g' h' : ℝ → ℝ) (c : ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x) (e0 : g c = h c) (e1 : g' c = h' c) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ c then g y else h y) (if x ≤ c then g' x else h' x) x := by
  rcases lt_trichotomy x c with hx | hx | hx
  · rw [if_pos hx.le]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_pos (le_of_lt hy)
  · subst hx
    rw [if_pos le_rfl]
    have hl : HasDerivWithinAt (fun y => if y ≤ x then g y else h y) (g' x) (Set.Iic x) x :=
      (hg x).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have hr : HasDerivWithinAt (fun y => if y ≤ x then g y else h y) (g' x) (Set.Ici x) x := by
      rw [e1]
      refine (hh x).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · rcases eq_or_lt_of_le (show x ≤ y from hy) with hxy | hlt
        · rw [← hxy, if_pos le_rfl, e0]
        · exact if_neg (not_le.2 hlt)
      · rw [if_pos le_rfl, e0]
    have := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 hx)]
    refine (hh x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (not_le.2 hy)

theorem OMA.dsin (A w s x : ℝ) :
    HasDerivAt (fun y => A * sin (w * (y - s))) (A * w * cos (w * (x - s))) x := by
  have h := ((((hasDerivAt_id' x).sub_const s).const_mul w).sin).const_mul A
  exact h.congr_deriv (by ring)

theorem OMA.dcos (A w s x : ℝ) :
    HasDerivAt (fun y => A * cos (w * (y - s))) (-(A * w) * sin (w * (x - s))) x := by
  have h := ((((hasDerivAt_id' x).sub_const s).const_mul w).cos).const_mul A
  exact h.congr_deriv (by ring)

theorem OMA.split (F gL gR : ℝ → ℝ) (hL : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), F x = gL x)
    (hR : ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1, F x = gR x) (cL : Continuous gL) (cR : Continuous gR) :
    IntervalIntegrable F volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, F x = (∫ x in (0 : ℝ)..(1 / 2), gL x) + ∫ x in (1 / 2 : ℝ)..1, gR x := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have iL : IntervalIntegrable F volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (cL.intervalIntegrable _ _)).congr_fun
        (fun x hx => (hL x hx).symm) measurableSet_Ioc)
  have iR : IntervalIntegrable F volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 (cR.intervalIntegrable _ _)).congr_fun
        (fun x hx => (hR x hx).symm) measurableSet_Ioc)
  refine ⟨iL.trans iR, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR]
  congr 1
  · rw [intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0]
    exact setIntegral_congr_fun measurableSet_Ioc hL
  · rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
    exact setIntegral_congr_fun measurableSet_Ioc hR

noncomputable def OMA.qq (t b x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 2 * t ^ 2 / b ^ 2 else 2 / b ^ 2

noncomputable def OMA.ff (t b x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then b / t * sin (t * π * (x - 0)) else b * sin (π * (x - 1 / 2))

noncomputable def OMA.f1 (t b x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then b * π * cos (t * π * (x - 0)) else b * π * cos (π * (x - 1 / 2))

noncomputable def OMA.f2 (t b x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -(b * π * (t * π)) * sin (t * π * (x - 0))
  else -(b * π * π) * sin (π * (x - 1 / 2))

theorem OMA.hff (t b : ℝ) (ht : 0 < t) (hs : sin (t * π * (1 / 2 - 0)) = 0)
    (hc : cos (t * π * (1 / 2 - 0)) = 1) (x : ℝ) :
    HasDerivAt (OMA.ff t b) (OMA.f1 t b x) x := by
  have hs' : sin (t * π * 2⁻¹) = 0 := by simpa using hs
  have hc' : cos (t * π * 2⁻¹) = 1 := by simpa using hc
  refine OMA.glue (fun y => b / t * sin (t * π * (y - 0))) (fun y => b * sin (π * (y - 1 / 2)))
    (fun y => b * π * cos (t * π * (y - 0))) (fun y => b * π * cos (π * (y - 1 / 2))) (1 / 2)
    (fun y => ?_) (fun y => OMA.dsin b π (1 / 2) y) ?_ ?_ x
  · have h := OMA.dsin (b / t) (t * π) 0 y
    refine h.congr_deriv ?_
    field_simp
  · simp [hs']
  · simp [hc']

theorem OMA.hf1 (t b : ℝ) (hs : sin (t * π * (1 / 2 - 0)) = 0)
    (hc : cos (t * π * (1 / 2 - 0)) = 1) (x : ℝ) :
    HasDerivAt (OMA.f1 t b) (OMA.f2 t b x) x := by
  have hs' : sin (t * π * 2⁻¹) = 0 := by simpa using hs
  have hc' : cos (t * π * 2⁻¹) = 1 := by simpa using hc
  refine OMA.glue (fun y => b * π * cos (t * π * (y - 0))) (fun y => b * π * cos (π * (y - 1 / 2)))
    (fun y => -(b * π * (t * π)) * sin (t * π * (y - 0)))
    (fun y => -(b * π * π) * sin (π * (y - 1 / 2))) (1 / 2)
    (fun y => OMA.dcos (b * π) (t * π) 0 y) (fun y => OMA.dcos (b * π) π (1 / 2) y) ?_ ?_ x
  · simp [hc']
  · simp [hs']

theorem OMA.ode (t b : ℝ) (ht : 0 < t) (hb : 0 < b) (x : ℝ) :
    2 / (b ^ 2 * π ^ 2) * OMA.f2 t b x + OMA.qq t b x * OMA.ff t b x = 0 := by
  have hpi := pi_pos
  unfold OMA.f2 OMA.qq OMA.ff
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

theorem OMA.normL (t b : ℝ) (ht : 0 < t) (hb : 0 < b)
    (hs2 : sin (2 * (t * π) * (1 / 2 - 0)) = 0) :
    ∫ x in (0 : ℝ)..(1 / 2), (b / t * sin (t * π * (x - 0))) ^ 2 * (2 * t ^ 2 / b ^ 2) = 1 / 2 := by
  have hpi := pi_pos
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun y => y - 1 / (2 * (t * π)) * sin (2 * (t * π) * (y - 0)))
        ((b / t * sin (t * π * (x - 0))) ^ 2 * (2 * t ^ 2 / b ^ 2)) x := by
    intro x _
    have h : HasDerivAt (fun y => y - 1 / (2 * (t * π)) * sin (2 * (t * π) * (y - 0)))
        (1 - 1 / (2 * (t * π)) * (2 * (t * π)) * cos (2 * (t * π) * (x - 0))) x :=
      (hasDerivAt_id' x).sub (OMA.dsin (1 / (2 * (t * π))) (2 * (t * π)) 0 x)
    refine h.congr_deriv ?_
    rw [show 2 * (t * π) * (x - 0) = 2 * (t * π * (x - 0)) by ring, cos_two_mul, cos_sq']
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [hs2]
  simp

theorem OMA.normR (b : ℝ) (hb : 0 < b) :
    ∫ x in (1 / 2 : ℝ)..1, (b * sin (π * (x - 1 / 2))) ^ 2 * (2 / b ^ 2) = 1 / 2 := by
  have hpi := pi_pos
  have hd : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun y => y - 1 / (2 * π) * sin (2 * π * (y - 1 / 2)))
        ((b * sin (π * (x - 1 / 2))) ^ 2 * (2 / b ^ 2)) x := by
    intro x _
    have h : HasDerivAt (fun y => y - 1 / (2 * π) * sin (2 * π * (y - 1 / 2)))
        (1 - 1 / (2 * π) * (2 * π) * cos (2 * π * (x - 1 / 2))) x :=
      (hasDerivAt_id' x).sub (OMA.dsin (1 / (2 * π)) (2 * π) (1 / 2) x)
    refine h.congr_deriv ?_
    rw [show 2 * π * (x - 1 / 2) = 2 * (π * (x - 1 / 2)) by ring, cos_two_mul, cos_sq']
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : 2 * π * ((1 : ℝ) - 1 / 2) = π := by ring
  simp only [e, sin_pi]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_401148.main := by
  rintro ⟨C, H⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnC : C < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hpi := pi_pos
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 4 * n := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt (t ^ 2 + 1) := ⟨_, rfl⟩
  have hb2 : b ^ 2 = t ^ 2 + 1 := by rw [hbdef, Real.sq_sqrt (by positivity)]
  have hbt : t < b := by
    rw [hbdef]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hb : 0 < b := lt_trans ht hbt
  have hs : sin (t * π * (1 / 2 - 0)) = 0 := by
    rw [show t * π * (1 / 2 - 0) = ((2 * n : ℕ) : ℝ) * π by rw [htdef]; push_cast; ring]
    exact sin_nat_mul_pi _
  have hc : cos (t * π * (1 / 2 - 0)) = 1 := by
    rw [show t * π * (1 / 2 - 0) = (n : ℝ) * (2 * π) by rw [htdef]; ring]
    exact cos_nat_mul_two_pi _
  have hs2 : sin (2 * (t * π) * (1 / 2 - 0)) = 0 := by
    rw [show 2 * (t * π) * (1 / 2 - 0) = ((4 * n : ℕ) : ℝ) * π by rw [htdef]; push_cast; ring]
    exact sin_nat_mul_pi _
  have hq := OMA.split (OMA.qq t b) (fun _ => 2 * t ^ 2 / b ^ 2) (fun _ => 2 / b ^ 2)
    (fun x hx => if_pos hx.2) (fun x hx => if_neg (not_le.2 hx.1)) (by fun_prop) (by fun_prop)
  have hxfq := OMA.split (fun x => x * OMA.ff t b x * OMA.qq t b x)
    (fun x => x * (b / t * sin (t * π * (x - 0))) * (2 * t ^ 2 / b ^ 2))
    (fun x => x * (b * sin (π * (x - 1 / 2))) * (2 / b ^ 2))
    (fun x hx => by simp only [OMA.ff, OMA.qq, if_pos hx.2])
    (fun x hx => by simp only [OMA.ff, OMA.qq, if_neg (not_le.2 hx.1)])
    (by fun_prop) (by fun_prop)
  have hffq := OMA.split (fun x => OMA.ff t b x ^ 2 * OMA.qq t b x)
    (fun x => (b / t * sin (t * π * (x - 0))) ^ 2 * (2 * t ^ 2 / b ^ 2))
    (fun x => (b * sin (π * (x - 1 / 2))) ^ 2 * (2 / b ^ 2))
    (fun x hx => by simp only [OMA.ff, OMA.qq, if_pos hx.2])
    (fun x hx => by simp only [OMA.ff, OMA.qq, if_neg (not_le.2 hx.1)])
    (by fun_prop) (by fun_prop)
  have hone : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  have hf1v : OMA.ff t b 1 = b := by
    simp only [OMA.ff, if_neg hone]
    rw [show π * ((1 : ℝ) - 1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one]
  have hf1d : OMA.f1 t b 1 = 0 := by
    simp only [OMA.f1, if_neg hone]
    rw [show π * ((1 : ℝ) - 1 / 2) = π / 2 by ring, cos_pi_div_two, mul_zero]
  have hf0 : OMA.ff t b 0 = 0 := by
    simp [OMA.ff]
  have key := H (OMA.qq t b) (OMA.ff t b) (OMA.f1 t b) (OMA.f2 t b) (2 / (b ^ 2 * π ^ 2))
    ?_ hq.1 ?_ (by positivity) (fun x _ => (OMA.hff t b ht hs hc x).hasDerivWithinAt)
    (fun x _ => (OMA.hf1 t b hs hc x).hasDerivWithinAt) (fun x _ => OMA.ode t b ht hb x) hf0 ?_ ?_
    1 (by norm_num)
  · rw [hf1v, abs_of_pos hb] at key
    have : (n : ℝ) < t := by rw [htdef]; linarith
    linarith
  · intro x _
    unfold OMA.qq
    split_ifs <;> positivity
  · rw [hq.2, intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    linarith
  · have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => 2 / (b ^ 2 * π ^ 2) * (OMA.ff t b y - y * OMA.f1 t b y))
          (x * OMA.ff t b x * OMA.qq t b x) x := by
      intro x _
      have h1 : HasDerivAt (fun y => y * OMA.f1 t b y) (1 * OMA.f1 t b x + x * OMA.f2 t b x) x :=
        (hasDerivAt_id' x).mul (OMA.hf1 t b hs hc x)
      have h2 : HasDerivAt (fun y => OMA.ff t b y - y * OMA.f1 t b y)
          (OMA.f1 t b x - (1 * OMA.f1 t b x + x * OMA.f2 t b x)) x :=
        (OMA.hff t b ht hs hc x).sub h1
      refine (h2.const_mul (2 / (b ^ 2 * π ^ 2))).congr_deriv ?_
      linear_combination (-x) * OMA.ode t b ht hb x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hxfq.1, hf1v, hf1d, hf0]
    ring
  · rw [hffq.2, OMA.normL t b ht hb hs2, OMA.normR b hb]
    norm_num
