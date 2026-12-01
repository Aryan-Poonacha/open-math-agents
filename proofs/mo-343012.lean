import OMAStatements.S_mo_343012
/- No answer or comment was displayed on the source question when read on 2026-11-29 UTC. The counterexample and proof are this submission’s own. Credit: @Aryan-Poonacha -/
namespace L2S343012
open MeasureTheory Set Filter Topology
open OMA.S_mo_343012
open scoped ENNReal BoundedContinuousFunction
noncomputable def weight (n : ℕ) : ℝ := (1/2 : ℝ)^n * (1/2)
theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
theorem weight_sum : HasSum weight 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_right (1/2:ℝ)
  norm_num [weight] at h ⊢
  exact h
variable {K : Type} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
noncomputable def mix (μ : ℕ → ProbabilityMeasure K) : ProbabilityMeasure K := by
  refine ⟨Measure.sum (fun n => ENNReal.ofReal (weight n) • (μ n : Measure K)), ⟨?_⟩⟩
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (weight_pos n).le) weight_sum.summable,
    weight_sum.tsum_eq, ENNReal.ofReal_one]

theorem mix_hasSum (μ : ℕ → ProbabilityMeasure K) (f : K →ᵇ ℝ) :
    HasSum (fun n => weight n * moments (μ n) f) (moments (mix μ) f) := by
  have hi := f.integrable (μ := (mix μ : Measure K))
  change Integrable _ (Measure.sum (fun n => ENNReal.ofReal (weight n) • (μ n : Measure K))) at hi
  simpa [mix, moments, integral_smul_measure, ENNReal.toReal_ofReal (weight_pos _).le] using
    hasSum_integral_measure hi

theorem mix_closure (μ : ℕ → ProbabilityMeasure K) (X : Set (ProbabilityMeasure K)) (hm : ∀ i, μ i ∈ X) :
    moments (mix μ) ∈ closure (convexHull ℝ (moments '' X)) := by
  classical
  let t (n : ℕ) := Finset.range (n+1)
  let c (n : ℕ) := (t n).centerMass weight (fun i => moments (μ i))
  have hc (n : ℕ) : c n ∈ convexHull ℝ (moments '' X) :=
    (t n).centerMass_mem_convexHull (fun i _ => (weight_pos i).le)
      (Finset.sum_pos (fun i _ => weight_pos i) ⟨0,by simp [t]⟩)
      (fun i _ => ⟨_, hm i,rfl⟩)
  refine mem_closure_of_tendsto (f := c) (b := atTop) ?_ (Eventually.of_forall hc)
  apply tendsto_pi_nhds.mpr
  intro f
  have h1 := weight_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 := (mix_hasSum μ f).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [c, t, Finset.centerMass, Pi.smul_apply, Finset.sum_apply, Function.comp_def,
    smul_eq_mul] using (h1.inv₀ one_ne_zero).mul h2
end L2S343012

namespace L2S343012
open Classical Set TopologicalSpace
open scoped BoundedContinuousFunction OnePoint
abbrev B := ℕ → Bool
abbrev K0 := OnePoint ℕ

noncomputable abbrev metricK : MetricSpace K0 := metrizableSpaceMetric K0
noncomputable def basisSeq : ℕ → Clopens B := by
  letI : Countable (Clopens B) := Clopens.countable_iff_secondCountable.mpr inferInstance
  exact (exists_surjective_nat (Clopens B)).choose

theorem basis_onto : Function.Surjective basisSeq := by
  letI : Countable (Clopens B) := Clopens.countable_iff_secondCountable.mpr inferInstance
  exact (exists_surjective_nat (Clopens B)).choose_spec

noncomputable def location (n : ℕ) (b : B) : K0 := by
  classical
  exact if b ∈ basisSeq n then (n : OnePoint ℕ) else ∞
theorem location_cont (n : ℕ) : Continuous (location n) := by
  classical
  apply Continuous.if _ continuous_const continuous_const
  change ∀ a ∈ frontier (basisSeq n : Set B), _
  simp [(basisSeq n).isClopen.frontier_eq]

theorem clopen_atom (n : ℕ) : IsClopen ({(n:K0)} : Set K0) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)

noncomputable def probe (n : ℕ) : K0 →ᵇ ℝ := BoundedContinuousFunction.indicator _ (clopen_atom n)

theorem probe_location (k n : ℕ) (b : B) :
    probe k (location n b) = if n=k ∧ b ∈ basisSeq k then 1 else 0 := by
  classical
  by_cases h : n=k
  · subst n
    by_cases hb : b ∈ basisSeq k <;> simp [probe,location,hb,BoundedContinuousFunction.indicator,Set.indicator]
  · by_cases hb : b ∈ basisSeq n <;> simp [probe,location,h,hb,BoundedContinuousFunction.indicator,Set.indicator]
end L2S343012

namespace L2S343012
open MeasureTheory Set Filter TopologicalSpace OMA.S_mo_343012
open scoped BoundedContinuousFunction
noncomputable local instance : MetricSpace K0 := metricK
local instance : MeasurableSpace K0 := borel K0
local instance : BorelSpace K0 := ⟨rfl⟩
noncomputable def branch (b : B) : ProbabilityMeasure K0 :=
  mix (fun n => diracProba (location n b))

theorem branch_sum (b : B) (f : K0 →ᵇ ℝ) :
    HasSum (fun n => weight n * f (location n b)) (moments (branch b) f) := by
  simpa [moments, diracProba, branch] using mix_hasSum (fun n => diracProba (location n b)) f

theorem branch_cont : Continuous branch := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  change Continuous (fun b => moments (branch b) f)
  simp_rw [← (branch_sum _ f).tsum_eq]
  apply continuous_tsum (u := fun n => weight n * ‖f‖)
  · intro n
    exact continuous_const.mul (f.continuous.comp (location_cont n))
  · exact weight_sum.summable.mul_right _
  · intro n b
    rw [norm_mul, Real.norm_of_nonneg (weight_pos n).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_pos n).le

open Classical in
theorem branch_probe (b : B) (k : ℕ) :
    moments (branch b) (probe k) = if b ∈ basisSeq k then weight k else 0 := by
  classical
  rw [← (branch_sum b (probe k)).tsum_eq, tsum_eq_single k]
  · by_cases h : b ∈ basisSeq k <;> simp [probe_location, h]
  · intro j hj
    simp [probe_location, hj]

theorem branch_inj : Function.Injective branch := by
  classical
  intro a b he
  by_contra hn
  obtain ⟨V,hV,ha,hsub⟩ := compact_exists_isClopen_in_isOpen (isOpen_compl_singleton (x := b)) hn
  obtain ⟨k,hk⟩ := basis_onto ⟨V,hV⟩
  have ha' : a ∈ basisSeq k := hk ▸ ha
  have hb' : b ∉ basisSeq k := by rw [hk]; exact fun h => hsub h rfl
  have hm := congrArg (fun μ => moments μ (probe k)) he
  simp only [branch_probe, if_pos ha', if_neg hb'] at hm
  exact (weight_pos k).ne' hm
end L2S343012

namespace L2S343012
open MeasureTheory Set TopologicalSpace OMA.S_mo_343012
open scoped BoundedContinuousFunction
noncomputable local instance : MetricSpace K0 := metricK
local instance : MeasurableSpace K0 := borel K0
local instance : BorelSpace K0 := ⟨rfl⟩
noncomputable def centre : ProbabilityMeasure K0 := mix fun n => branch (denseSeq B n)

theorem positive_probe (k : ℕ) (h : (basisSeq k : Set B).Nonempty) :
    0 < moments centre (probe k) := by
  classical
  obtain ⟨i,hi⟩ := (denseRange_denseSeq B).exists_mem_open (basisSeq k).isOpen h
  have H := mix_hasSum (fun n => branch (denseSeq B n)) (probe k)
  change 0 < moments (mix _) (probe k)
  rw [← H.tsum_eq]
  refine H.summable.tsum_pos ?_ i ?_
  · intro n
    rw [branch_probe]
    split_ifs
    · exact mul_nonneg (weight_pos _).le (weight_pos _).le
    · simp
  · have hi' : denseSeq B i ∈ basisSeq k := hi
    rw [branch_probe, if_pos hi']
    exact mul_pos (weight_pos _) (weight_pos _)

theorem zero_hull (Y : Set (ProbabilityMeasure K0)) (k : ℕ)
    (hy : ∀ μ ∈ Y, moments μ (probe k) = 0)
    (hc : moments centre ∈ closure (convexHull ℝ (moments '' Y))) :
    moments centre (probe k) = 0 := by
  let Z : Set ((K0 →ᵇ ℝ) → ℝ) := {v | v (probe k) = 0}
  have hZ : IsClosed Z := isClosed_eq (continuous_apply _) continuous_const
  have hcv : Convex ℝ Z := by
    intro v hv w hw a b _ _ _
    change a * v (probe k) + b * w (probe k) = 0
    simp [show v (probe k)=0 from hv,show w (probe k)=0 from hw]
  exact (closure_minimal (convexHull_min (by rintro _ ⟨μ,hμ,rfl⟩; exact hy μ hμ) hcv) hZ) hc

theorem all_branches (Y : Set (ProbabilityMeasure K0)) (hY : IsClosed Y) (hYX : Y ⊆ range branch)
    (hc : moments centre ∈ closure (convexHull ℝ (moments '' Y))) : ∀ b, branch b ∈ Y := by
  classical
  intro b
  by_contra hb
  have ho : IsOpen ((branch ⁻¹' Y)ᶜ) := (hY.preimage branch_cont).isOpen_compl
  obtain ⟨V,hV,hbV,hsub⟩ := compact_exists_isClopen_in_isOpen ho (show b ∈ _ from hb)
  obtain ⟨k,hk⟩ := basis_onto ⟨V,hV⟩
  have hpos := positive_probe k (show (basisSeq k : Set B).Nonempty by rw [hk]; exact ⟨b,hbV⟩)
  apply hpos.ne'
  refine zero_hull Y k ?_ hc
  intro μ hμ
  obtain ⟨a,rfl⟩ := hYX hμ
  rw [branch_probe, if_neg]
  intro h
  rw [hk] at h
  exact hsub h hμ

theorem impossible_count (h : Countable B) : False := by
  letI := h
  obtain ⟨s,hs⟩ := exists_surjective_nat B
  obtain ⟨i,hi⟩ := hs (fun n => !(s n n))
  have hbad := congrFun hi i
  cases h : s i i <;> simp [h] at hbad

end L2S343012

open L2S343012 MeasureTheory Set TopologicalSpace OMA.S_mo_343012 in
theorem OMA.solution : type_of% @OMA.S_mo_343012.main := by
  classical
  intro hall
  letI : MetricSpace K0 := metricK
  letI : MeasurableSpace K0 := borel K0
  letI : BorelSpace K0 := ⟨rfl⟩
  let X := range branch
  have hX : IsClosed X := (isCompact_range branch_cont).isClosed
  have hc : moments centre ∈ closure (convexHull ℝ (moments '' X)) :=
    mix_closure _ X (fun i => ⟨denseSeq B i,rfl⟩)
  obtain ⟨Y,hY,hYX,hcY,hsize⟩ := hall K0 X hX centre hc
  have hBY := all_branches Y hY hYX hcY
  let f : B → Y := fun b => ⟨branch b,hBY b⟩
  have hf : Function.Injective f := fun a b h => branch_inj (congrArg Subtype.val h)
  letI : Countable K0 := (inferInstance : Countable (Option ℕ))
  letI : Countable Y := Cardinal.mk_le_aleph0_iff.mp (hsize.trans Cardinal.mk_le_aleph0)
  exact impossible_count hf.countable
