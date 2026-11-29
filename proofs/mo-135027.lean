import OMAStatements.S_mo_135027

namespace CountablePath
open MeasureTheory Filter Set
open scoped ENNReal Topology

abbrev Sample := {s : Set ℝ // s.Countable}

def large (A : Set Sample) : Prop := ∃ s : Sample, ∀ t : Sample, s.val ⊆ t.val → t ∈ A

lemma large_mono {A B : Set Sample} (h : large A) (h' : A ⊆ B) : large B := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s, fun t ht => h' (hs t ht)⟩

lemma large_meet {A B : Set Sample} (hA : large A) (hB : large B) : (A ∩ B).Nonempty := by
  obtain ⟨s,hs⟩ := hA
  obtain ⟨t,ht⟩ := hB
  let u : Sample := ⟨s.val ∪ t.val, s.property.union t.property⟩
  exact ⟨u, hs u subset_union_left, ht u subset_union_right⟩

lemma large_disjoint {A B : Set Sample} (h : Disjoint A B) (ha : large A) : ¬ large B := by
  intro hb
  obtain ⟨x,hx,hx'⟩ := large_meet ha hb
  exact Set.disjoint_left.mp h hx hx'

lemma large_univ : large univ := ⟨⟨∅, countable_empty⟩, by simp⟩

lemma large_empty : ¬large ∅ := by
  rintro ⟨s,hs⟩
  exact hs s (by rfl)

lemma large_inter (A : ℕ → Set Sample) (hA : ∀ i, large (A i)) : large (⋂ i, A i) := by
  choose s hs using hA
  refine ⟨⟨⋃ i, (s i).val, countable_iUnion (fun i => (s i).property)⟩, ?_⟩
  intro t ht
  exact mem_iInter.mpr (fun i => hs i t ((subset_iUnion _ i).trans ht))

lemma large_or_union (A : ℕ → Set Sample) (hA : ∀ i, large (A i) ∨ large (A i)ᶜ) :
    large (⋃ i, A i) ↔ ∃ i, large (A i) := by
  constructor
  · intro h
    by_contra! hn
    have hc := large_inter (fun i => (A i)ᶜ) (fun i => (hA i).resolve_left (hn i))
    rw [← compl_iUnion] at hc
    exact large_disjoint disjoint_compl_right h hc
  · rintro ⟨i,hi⟩
    exact large_mono hi (subset_iUnion _ i)

abbrev events : MeasurableSpace Sample where
  MeasurableSet' A := large A ∨ large Aᶜ
  measurableSet_empty := Or.inr (by simpa using large_univ)
  measurableSet_compl A h := by simpa only [compl_compl, or_comm] using h
  measurableSet_iUnion A h := by
    by_cases H : ∃ i, large (A i)
    · exact Or.inl ((large_or_union A h).mpr H)
    · push Not at H
      exact Or.inr (by simpa only [compl_iUnion] using (large_inter (fun i => (A i)ᶜ) (fun i => (h i).resolve_left (H i))))

noncomputable def prob : @Measure Sample events := by
  classical
  letI := events
  apply Measure.ofMeasurable (fun A _ => if large A then 1 else 0)
  · simp [large_empty]
  · intro A h hd
    have he := large_or_union A h
    by_cases H : ∃ i, large (A i)
    · obtain ⟨i,hi⟩ := H
      rw [if_pos (he.mpr ⟨i,hi⟩), tsum_eq_single i]
      · rw [if_pos hi]
      · intro j hji
        exact if_neg (large_disjoint (hd hji.symm) hi)
    · push Not at H
      simp [he, H]

lemma prob_univ : prob univ = 1 := by
  classical
  let _ := events
  simp [prob, Measure.ofMeasurable_apply _ MeasurableSet.univ, large_univ]

lemma ae_large {A : Set Sample} (ha : large A) : ∀ᵐ ω ∂prob, ω ∈ A := by
  classical
  let _ := events
  have hm : MeasurableSet A := Or.inl ha
  apply ae_iff.mpr
  change prob Aᶜ = 0
  simp [prob, Measure.ofMeasurable_apply _ hm.compl, large_disjoint disjoint_compl_right ha]

lemma containing (t : ℝ) : large {ω : Sample | t ∈ ω.val} :=
  ⟨⟨{t}, countable_singleton t⟩, fun _ h => h (mem_singleton t)⟩

end CountablePath

open CountablePath MeasureTheory Set Filter
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_135027.main := by
  classical
  intro hall
  let _ := events
  have : IsProbabilityMeasure prob := ⟨prob_univ⟩
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hu : μ univ = 1 := by simp [μ, Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨by rw [hu]; simp⟩
  let E := Lp ℝ 2 μ
  let u : E := Lp.const 2 μ (1 : ℝ)
  let path (ω : Sample) (t : ℝ) : ℝ := if t ∈ ω.val then 0 else 1
  let f : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : E => min 1 ‖z‖) (continuous_const.min continuous_norm) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (norm_nonneg z))]
      exact min_le_left _ _)
  have hunit : ‖u‖ = 1 := by
    simp [u, Lp.norm_const' (p := 2) (μ := μ) (c := (1 : ℝ)) (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),
      measureReal_def, hu]
  have he := hall Sample prob 0 1 (fun _ => path) (fun _ _ => 0) (fun _ _ => u)
    (fun _ => (0 : E)) (fun _ => measurable_const) measurable_const
  have hm (t : ℝ) : Measurable (fun ω => path ω t) := by
    have h : MeasurableSet {ω : Sample | t ∈ ω.val} := Or.inl (containing t)
    exact Measurable.ite h measurable_const measurable_const
  have hp (ω : Sample) : (fun t => u t) =ᵐ[μ] path ω := by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ)), ω.property.ae_notMem μ] with t ht hn
    simpa [u, path, hn, Function.const] using ht
  have he' := he (fun _ t _ => hm t) (fun _ _ => measurable_const) (fun _ ω => hp ω)
    (fun _ => Lp.coeFn_zero _ _ _)
  have fd (k : ℕ) (t : Fin k → Icc (0 : ℝ) 1) (g : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
      (∫ ω, g (fun i => path ω (t i)) ∂prob) = ∫ _ : Sample, g (fun _ => 0) ∂prob := by
    apply integral_congr_ae
    have h : ∀ᵐ ω ∂prob, ∀ i, (t i).val ∈ ω.val :=
      ae_all_iff.mpr (fun i => ae_large (containing (t i)))
    filter_upwards [h] with ω hω
    simp [path, hω]
  have lim := he' (fun k t g => by simpa only [fd k t g] using
    (tendsto_const_nhds : Tendsto (fun _ : PNat => ∫ _ : Sample, g (fun _ => 0) ∂prob) atTop _))
    (fun ε hε => ⟨{u}, isCompact_singleton, fun _ => by
      simp only [Set.preimage_const_of_mem (Set.mem_singleton u), measure_univ, ENNReal.toReal_one]
      linarith⟩) f
  change Tendsto (fun _ : PNat => ∫ _ : Sample, f u ∂prob) atTop (𝓝 (∫ _ : Sample, f 0 ∂prob)) at lim
  have hbad : f u = f 0 := by simpa using (tendsto_nhds_unique tendsto_const_nhds lim)
  simp [f, hunit] at hbad
