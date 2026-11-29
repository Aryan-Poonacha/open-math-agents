import OMAStatements.S_mo_168970

namespace OMA.P_mo_168970

open MeasureTheory ProbabilityTheory

/-- There is a subset of the real line that is not Borel. -/
theorem exists_nonmeasurable : ∃ N : Set ℝ, ¬ MeasurableSet N := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h1 : Cardinal.mk {t : Set ℝ | MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (Set.Iio : ℝ → Set ℝ))] t} ≤ Cardinal.continuum := by
    apply MeasurableSpace.cardinal_measurableSet_le_continuum
    calc Cardinal.mk (Set.range (Set.Iio : ℝ → Set ℝ)) ≤ Cardinal.mk ℝ := Cardinal.mk_range_le
      _ = Cardinal.continuum := Cardinal.mk_real
  have hm : ∀ t : Set ℝ, MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (Set.Iio : ℝ → Set ℝ))] t := by
    intro t
    have h := hcon t
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio] at h
    exact h
  have h2 : Cardinal.mk (Set ℝ) ≤ Cardinal.mk {t : Set ℝ | MeasurableSet[MeasurableSpace.generateFrom
      (Set.range (Set.Iio : ℝ → Set ℝ))] t} :=
    Cardinal.mk_le_of_injective (f := fun t => ⟨t, hm t⟩) fun a b hab => congrArg Subtype.val hab
  have h3 := h2.trans h1
  rw [Cardinal.mk_set, Cardinal.mk_real] at h3
  exact absurd h3 (not_le.mpr (Cardinal.cantor _))

theorem exists_equiv : Nonempty (ℝ ≃ᵐ ℝ × ℝ) := by
  have hR : ¬ Countable ℝ := fun h => Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)
  have hRR : ¬ Countable (ℝ × ℝ) := fun h =>
    hR (Function.Injective.countable (f := fun x : ℝ => ((x, 0) : ℝ × ℝ))
      fun a b hab => congrArg Prod.fst hab)
  exact ⟨PolishSpace.measurableEquivOfNotCountable hR hRR⟩

open Classical in
/-- The process: `h * ω`, changed at the single sample `ω = (e h).1` when `(e h).2 ∈ N`. -/
noncomputable def Wf (N : Set ℝ) (e : ℝ ≃ᵐ ℝ × ℝ) (h ω : ℝ) : ℝ :=
  h * ω + if ((e h).1 = ω ∧ (e h).2 ∈ N) then 1 else 0

theorem Wf_off (N : Set ℝ) (e : ℝ ≃ᵐ ℝ × ℝ) (h ω : ℝ) (hω : (e h).1 ≠ ω) :
    Wf N e h ω = h * ω := by
  unfold Wf
  rw [if_neg (fun hh => hω hh.1), add_zero]

theorem Wf_measurable (N : Set ℝ) (e : ℝ ≃ᵐ ℝ × ℝ) (h : ℝ) : Measurable (Wf N e h) := by
  unfold Wf
  refine (measurable_const.mul measurable_id).add
    (Measurable.ite ?_ measurable_const measurable_const)
  refine Set.Subsingleton.measurableSet ?_
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩
  exact hx.symm.trans hy

/-- No sample path is Borel measurable. -/
theorem path_not_measurable (N : Set ℝ) (hN : ¬ MeasurableSet N) (e : ℝ ≃ᵐ ℝ × ℝ) (ω : ℝ) :
    ¬ Measurable (fun h => Wf N e h ω) := by
  intro hm
  have hφ : Measurable (fun t : ℝ => e.symm (ω, t)) := e.symm.measurable.comp measurable_prodMk_left
  have hg : Measurable (fun t : ℝ => Wf N e (e.symm (ω, t)) ω - e.symm (ω, t) * ω) :=
    (hm.comp hφ).sub (hφ.mul measurable_const)
  have hset : N = (fun t : ℝ => Wf N e (e.symm (ω, t)) ω - e.symm (ω, t) * ω) ⁻¹' {1} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Wf, MeasurableEquiv.apply_symm_apply,
      true_and, add_sub_cancel_left]
    by_cases ht : t ∈ N
    · simp [ht]
    · simp [ht]
  apply hN
  rw [hset]
  exact hg (measurableSet_singleton 1)

end OMA.P_mo_168970

open OMA.P_mo_168970 MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168970.main) := by
  intro hmain
  obtain ⟨N, hN⟩ := exists_nonmeasurable
  obtain ⟨e⟩ := exists_equiv
  have hprob : IsProbabilityMeasure (gaussianReal 0 1).completion :=
    ⟨(Measure.completion_apply (gaussianReal 0 1) Set.univ).trans measure_univ⟩
  -- finite sets are null
  have hfin : ∀ T : Set ℝ, T.Finite → (gaussianReal 0 1).completion T = 0 := by
    intro T hT
    rw [Measure.completion_apply]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (hT.measure_zero volume)
  have hnull : ∀ f : ℝ → ℝ, Measurable f →
      @Measurable (NullMeasurableSpace ℝ (gaussianReal 0 1)) ℝ _ _ f :=
    fun f hf s hs => (hf hs).nullMeasurableSet
  have hae := hmain ℝ (NullMeasurableSpace ℝ (gaussianReal 0 1)) (gaussianReal 0 1).completion
    (Wf N e) inferInstance (fun h => hnull _ (Wf_measurable N e h)) ?_
  · have hfalse : ∀ᵐ ω ∂(gaussianReal 0 1).completion, False :=
      hae.mono fun ω hω => path_not_measurable N hN e ω hω
    have h0 : (gaussianReal 0 1).completion = 0 :=
      ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse)
    exact IsProbabilityMeasure.ne_zero _ h0
  · intro n h a
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (∑ i, a i * h i) * x := ⟨_, rfl⟩
    have hgm : Measurable g := by
      rw [hg]
      exact measurable_const.mul measurable_id
    have hT : (gaussianReal 0 1).completion (⋃ i : Fin n, {(e (h i)).1}) = 0 :=
      hfin _ (Set.finite_iUnion fun i => Set.finite_singleton _)
    have hEq : (fun ω : NullMeasurableSpace ℝ (gaussianReal 0 1) => ∑ i, a i * Wf N e (h i) ω)
        =ᵐ[(gaussianReal 0 1).completion] g := by
      have hpt : ∀ x : ℝ, x ∈ (⋃ i : Fin n, {(e (h i)).1} : Set ℝ)ᶜ →
          ∑ i, a i * Wf N e (h i) x = g x := by
        intro x hx
        rw [hg]
        show ∑ i, a i * Wf N e (h i) x = (∑ i, a i * h i) * x
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Wf_off N e (h i) x (fun hh => hx (Set.mem_iUnion.mpr ⟨i, hh.symm⟩)), mul_assoc]
      filter_upwards [compl_mem_ae_iff.mpr hT] with ω hω
      exact hpt ω hω
    have hmap : @Measure.map (NullMeasurableSpace ℝ (gaussianReal 0 1)) ℝ _ _ g
        (gaussianReal 0 1).completion = Measure.map g (gaussianReal 0 1) := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply (hnull g hgm) hs, Measure.map_apply hgm hs]
      exact Measure.completion_apply _ _
    refine (Measure.map_congr hEq).trans (hmap.trans ?_)
    rw [hg, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp [smul_eq_mul, sq_abs]
