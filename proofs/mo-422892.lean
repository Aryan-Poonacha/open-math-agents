import OMAStatements.S_mo_422892

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
open OMA.S_mo_422892

namespace CrossingLaws
variable {T : ℕ}

abbrev Time (T : ℕ) := Fin (T+1)
abbrev Hist {T : ℕ} (i : Time T) := {k : Time T // k ≤ i} → ℝ

def value (i : Time T) (x : Path T) : ℝ := x i
def past (i : Time T) (x : Path T) : Hist i := fun k => value k.val x

lemma value_cont (i : Time T) : Continuous (value i) := continuous_subtype_val.comp (continuous_apply i)
lemma past_cont (i : Time T) : Continuous (past i) :=
  continuous_pi (fun k => value_cont k.val)

abbrev histSigma (i : Time T) : MeasurableSpace (Path T) := MeasurableSpace.comap (past i) inferInstance

lemma value_past (i : Time T) (k : Time T) (hki : k ≤ i) :
    Measurable[histSigma i] (value k) :=
  (measurable_pi_apply (X := fun _ : {k : Time T // k ≤ i} => ℝ) ⟨k,hki⟩).comp
    (Measurable.of_comap_le (le_refl _))

def history (T : ℕ) : Filtration (Time T) (inferInstance : MeasurableSpace (Path T)) where
  seq := histSigma
  mono' := by
    intro i j hij
    apply measurable_iff_comap_le.mp
    let _ := histSigma j
    exact measurable_pi_lambda _ (fun k => value_past j k (k.2.trans hij))
  le' i := (past_cont i).measurable.comap_le

lemma value_int (P : ProbabilityMeasure (Path T)) (i : Time T) :
    Integrable (value i) (P : Measure (Path T)) :=
  integrableOn_univ.mp ((value_cont i).continuousOn.integrableOn_compact isCompact_univ)

-- The two weighted distributions on observed histories agree exactly when the
-- coordinate integrals agree on every observable event.
noncomputable def weighted (P : ProbabilityMeasure (Path T)) (i j : Time T) : Measure (Hist i) :=
  ((P : Measure (Path T)).withDensity (fun x => ENNReal.ofReal (value j x))).map (past i)

lemma weighted_finite (P : ProbabilityMeasure (Path T)) (i j : Time T) :
    IsFiniteMeasure (weighted P i j) := by
  have := isFiniteMeasure_withDensity_ofReal (value_int P j).hasFiniteIntegral
  unfold weighted
  infer_instance

lemma weighted_apply (P : ProbabilityMeasure (Path T)) (i j : Time T) {A : Set (Hist i)}
    (hA : MeasurableSet A) : weighted P i j A =
      ENNReal.ofReal (∫ x in past i ⁻¹' A, value j x ∂(P : Measure (Path T))) := by
  rw [weighted, Measure.map_apply (past_cont i).measurable hA,
    withDensity_apply _ ((past_cont i).measurable hA),
    ofReal_integral_eq_lintegral_ofReal (value_int P j).integrableOn]
  exact Eventually.of_forall (fun x => (x j).2.1)

lemma weighted_test (P : ProbabilityMeasure (Path T)) (i j : Time T)
    (g : Hist i →ᵇ ℝ) :
    (∫ y, g y ∂weighted P i j) = ∫ x, value j x * g (past i x) ∂(P : Measure (Path T)) := by
  unfold weighted
  rw [integral_map (past_cont i).aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ((value_cont j).measurable.ennreal_ofReal)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have h (x : Path T) : 0 ≤ value j x := (x j).2.1
  simp [ENNReal.toReal_ofReal (h _)]

def weakM (P : ProbabilityMeasure (Path T)) : Prop :=
  ∀ i j : Time T, i ≤ j → ∀ g : Hist i →ᵇ ℝ,
    (∫ x, value i x * g (past i x) ∂(P : Measure (Path T))) =
    ∫ x, value j x * g (past i x) ∂(P : Measure (Path T))

lemma weak_iff (P : ProbabilityMeasure (Path T)) :
    weakM P ↔ ∃ F : Filtration (Time T) (inferInstance : MeasurableSpace (Path T)),
      Martingale value F (P : Measure (Path T)) := by
  constructor
  · intro hw
    have had : StronglyAdapted (history T) value :=
      fun i => (value_past i i le_rfl).stronglyMeasurable
    refine ⟨history T, had, fun i j hij => ?_⟩
    have := weighted_finite P i i
    have := weighted_finite P i j
    have he : weighted P i i = weighted P i j :=
      ext_of_forall_integral_eq_of_IsFiniteMeasure (fun g => by
        rw [weighted_test, weighted_test]; exact hw i j hij g)
    apply Filter.EventuallyEq.symm
    apply ae_eq_condExp_of_forall_setIntegral_eq ((history T).le i) (value_int P j)
      (fun _ _ _ => (value_int P i).integrableOn) _ (had i).aestronglyMeasurable
    intro s hs _
    obtain ⟨A,hA,rfl⟩ := hs
    have he' := congrArg (fun μ : Measure (Hist i) => μ A) he
    change weighted P i i A = weighted P i j A at he'
    rw [weighted_apply _ _ _ hA, weighted_apply _ _ _ hA] at he'
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x => (x i).2.1))
      (integral_nonneg (fun x => (x j).2.1))).mp he'
  · rintro ⟨F,hm⟩ i j hij g
    have hm' : Measurable[F i] (past i) := by
      let _ := F i
      exact measurable_pi_lambda _ (fun k =>
        (hm.stronglyMeasurable k.val).measurable.mono (F.mono k.2) le_rfl)
    have he : weighted P i i = weighted P i j := by
      ext A hA
      rw [weighted_apply _ _ _ hA, weighted_apply _ _ _ hA, hm.setIntegral_eq hij (hm' hA)]
    rw [← weighted_test, ← weighted_test, he]

lemma weak_closed : IsClosed {P : ProbabilityMeasure (Path T) | weakM P} := by
  have hc (i j : Time T) (g : Hist i →ᵇ ℝ) :
      Continuous (fun P : ProbabilityMeasure (Path T) =>
        ∫ x, value j x * g (past i x) ∂(P : Measure (Path T))) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, (value_cont j).mul (g.continuous.comp (past_cont i))⟩ : C(Path T, ℝ))
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ : i ≤ j =>
    isClosed_iInter (fun g => isClosed_eq (hc i i g) (hc i j g))))) |> fun h => by
      simpa only [weakM, Set.ofPred_forall] using h

end CrossingLaws

namespace CrossingLaws
variable {T : ℕ}

def ends (T : ℕ) : Set (Path T) :=
  {x | value 0 x = 1 / 2 ∧ (value (Fin.last T) x = 0 ∨ value (Fin.last T) x = 1)}

lemma ends_closed : IsClosed (ends T) :=
  (isClosed_eq (value_cont 0) continuous_const).inter
    ((isClosed_eq (value_cont (Fin.last T)) continuous_const).union
      (isClosed_eq (value_cont (Fin.last T)) continuous_const))

lemma closed_mass {K : Set (Path T)} (h : IsClosed K) :
    UpperSemicontinuous (fun P : ProbabilityMeasure (Path T) => (P : Measure (Path T)) K) :=
  upperSemicontinuous_iff_limsup_le.mpr (fun _ =>
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id h)

lemma real_closed_mass {K : Set (Path T)} (h : IsClosed K) :
    UpperSemicontinuous (fun P : ProbabilityMeasure (Path T) => ((P : Measure (Path T)) K).toReal) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  convert (closed_mass h).isClosed_preimage (ENNReal.ofReal c) using 1
  ext P
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (P : Measure (Path T)) K)).symm

lemma admiss_closed : IsClosed {P : ProbabilityMeasure (Path T) | admissible P} := by
  have h := ((closed_mass (ends_closed (T := T))).isClosed_preimage 1).inter weak_closed
  convert h using 1
  ext P
  change ((_ ∧ _) ↔ 1 ≤ (P : Measure (Path T)) (ends T) ∧ weakM P)
  rw [weak_iff]
  apply and_congr_left
  intro _
  change (ends T ∈ ae (P : Measure (Path T))) ↔ _
  rw [mem_ae_iff_prob_eq_one ends_closed.measurableSet]
  exact ⟨fun h => h.ge, fun h => le_antisymm (prob_le_one) h⟩

lemma event_closed (ε d : ℝ) (k : ℕ) : IsClosed (crossingEvent (T := T) ε d k) := by
  classical
  unfold crossingEvent
  simp only [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite (fun s => isClosed_iUnion_of_finite (fun t => ?_))
  by_cases ho : ∀ i j : Fin k, i < j → t i < s j
  · simp only [and_iff_left ho, Set.ofPred_forall]
    refine isClosed_iInter (fun i => ?_)
    by_cases hst : s i < t i
    · simp only [hst, true_and, Set.ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le continuous_const (by fun_prop))
    · simp [hst]
  · simp [ho]

lemma expected_usc (ε : ℝ) : UpperSemicontinuous (expectedCrossings (T := T) ε) :=
  upperSemicontinuous_sum (fun k _ =>
    (real_closed_mass (event_closed ε 1 k)).add (real_closed_mass (event_closed ε (-1) k)))

end CrossingLaws

namespace CrossingLaws
variable {T : ℕ}

noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩

noncomputable def branch (T : ℕ) (bit : Set.Icc (0 : ℝ) 1) : Path T :=
  fun i => if i = Fin.last T then bit else half

lemma nonempty_admissible (hT : 1 ≤ T) : {P : ProbabilityMeasure (Path T) | admissible P}.Nonempty := by
  classical
  let a := branch T 0
  let b := branch T 1
  let P : ProbabilityMeasure (Path T) := ⟨bernoulliMeasure a b half, inferInstance⟩
  have h0 : (0 : Time T) ≠ Fin.last T := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
    omega
  have ha : a ∈ ends T := by simp [a, ends, value, branch, h0, half]
  have hb : b ∈ ends T := by simp [b, ends, value, branch, h0, half]
  refine ⟨P, ?_, (weak_iff P).mp ?_⟩
  · change ends T ∈ ae (bernoulliMeasure a b half)
    rw [mem_ae_iff_prob_eq_one ends_closed.measurableSet]
    exact bernoulliMeasure_apply_of_mem_of_mem _ ends_closed.measurableSet ha hb
  · intro i j hij g
    by_cases he : i = j
    · subst j
      rfl
    have hlt : i < j := lt_of_le_of_ne hij he
    have hi : i ≠ Fin.last T := (hlt.trans_le (Fin.le_last j)).ne
    have hhist : past i b = past i a := by
      funext k
      have hk : k.val ≠ Fin.last T := (k.2.trans_lt (hlt.trans_le (Fin.le_last j))).ne
      simp [past, value, a, b, branch, hk]
    change (∫ x, value i x * g (past i x) ∂bernoulliMeasure a b half) =
      ∫ x, value j x * g (past i x) ∂bernoulliMeasure a b half
    rw [integral_bernoulliMeasure, integral_bernoulliMeasure, hhist]
    by_cases hj : j = Fin.last T <;>
      simp [value, a, b, branch, hi, hj, half, smul_eq_mul] <;> ring

end CrossingLaws

theorem OMA.solution : type_of% @OMA.S_mo_422892.main := by
  intro T hT ε _ _
  obtain ⟨P,hP,hm⟩ := ((CrossingLaws.expected_usc (T := T) ε).upperSemicontinuousOn _).exists_isMaxOn
    (CrossingLaws.nonempty_admissible hT) CrossingLaws.admiss_closed.isCompact
  exact ⟨P,hP,fun Q hQ => hm hQ⟩
