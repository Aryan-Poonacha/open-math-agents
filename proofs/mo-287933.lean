import OMAStatements.S_mo_287933

open OMA.S_mo_287933 MeasureTheory Set Metric

namespace OMA.Mo287933

variable {R : ℝ} {n : ℕ}

theorem openPierce (l : E × E) : IsOpen {d : Disk R | pierces l d} := by
  unfold pierces
  apply isOpen_lt <;> fun_prop

theorem measurableHits : Measurable (maxHits (R:=R) (n:=n)) := by
  classical
  let F (s : Finset (Fin n)) (d : Fin n → Disk R) := if achievable d s then s.card else 0
  have eqm : maxHits (R:=R) (n:=n) = Finset.univ.sup' Finset.univ_nonempty F := by
    funext d; simp only [Finset.sup'_apply]; rfl
  rw [eqm]
  apply Finset.measurable_sup'
  intro s _
  unfold F
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {d : Fin n → Disk R | achievable d s} =
      ⋃ l : E × E, ⋂ i ∈ s, {d | pierces l (d i)} := by
    ext d; simp [achievable]
  rw [eq]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro l
  apply isOpen_biInter_finset
  intro i _
  exact (openPierce (R:=R) l).preimage (show Continuous (fun d : Fin n → Disk R => d i) from continuous_apply i)

theorem max_le (d : Fin n → Disk R) : maxHits d ≤ n := by
  classical
  apply Finset.sup'_le
  intro s _
  split_ifs
  · exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  · exact Nat.zero_le _

theorem hit_le (d : Fin n → Disk R) (s : Finset (Fin n)) (hs : achievable d s) :
    s.card ≤ maxHits d := by
  classical
  have h := Finset.le_sup' (s:=Finset.univ)
    (fun t : Finset (Fin n) => if achievable d t then t.card else 0) (Finset.mem_univ s)
  simpa only [maxHits,if_pos hs] using h

theorem uniformLines (R : ℝ) : ∃ L : Finset (E × E), ∀ d : Disk R, ∃ l ∈ L, pierces l d := by
  classical
  let U (l : E × E) := {d : Disk R | pierces l d}
  have cov : (univ : Set (Disk R)) ⊆ ⋃ l, U l := by
    intro d _
    refine mem_iUnion.mpr ⟨(d.1.val,d.2.val),?_⟩
    have hw : ‖d.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp d.2.property
    simp [U,pierces,hw]
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover U openPierce cov
  exact ⟨L,fun d => by simpa [U] using hL (mem_univ d)⟩

theorem counting (L : Finset (E × E))
    (hL : ∀ d : Disk R, ∃ l ∈ L, pierces l d) (d : Fin n → Disk R) :
    n ≤ L.card * maxHits d := by
  classical
  choose line member hline using fun i => hL (d i)
  have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=L) (f:=line)
    (fun i _ => member i)
  calc
    n = ∑ l ∈ L, (Finset.univ.filter (fun i => line i = l)).card := by simpa using h
    _ ≤ ∑ _l ∈ L, maxHits d := by
      apply Finset.sum_le_sum
      intro l _
      apply hit_le
      refine ⟨l,fun i hi => ?_⟩
      rw [← (Finset.mem_filter.mp hi).2]
      exact hline i
    _ = _ := by simp [Nat.mul_comm]

theorem lawProb (hR : 1 < R) : IsProbabilityMeasure (diskLaw R) := by
  have he : centerMass R univ = (volume : Measure E) (closedBall 0 R) := by
    rw [centerMass,comap_subtype_coe_apply measurableSet_closedBall]
    rw [image_univ,Subtype.range_coe]
  letI : IsFiniteMeasure (centerMass R) := ⟨he ▸ measure_closedBall_lt_top⟩
  letI : NeZero (centerMass R) := ⟨fun h => by
    rw [h] at he
    exact (measure_closedBall_pos volume 0 (by linarith : 0<R)).ne' he.symm⟩
  letI : NeZero ((volume : Measure E).toSphere) := ⟨Measure.toSphere_ne_zero volume⟩
  unfold diskLaw
  infer_instance

end OMA.Mo287933

open OMA.Mo287933

theorem OMA.solution : type_of% @OMA.S_mo_287933.main := by
  intro R hR
  obtain ⟨L,hL⟩ := uniformLines R
  let m : ℝ := L.card + 1
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨1/m,1,by positivity,one_pos,0,fun n _ => ?_⟩
  letI := lawProb hR
  let μ : Measure (Fin n → Disk R) := Measure.pi (fun _ => diskLaw R)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let f (d : Fin n → Disk R) : ℝ := maxHits d
  have up (d) : f d ≤ (n:ℝ) := by dsimp [f]; exact_mod_cast max_le d
  have lo (d) : (1/m)*(n:ℝ) ≤ f d := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hm]
    have h : (n:ℝ) ≤ (L.card:ℝ)*f d := by dsimp [f]; exact_mod_cast counting L hL d
    have hn : 0 ≤ f d := Nat.cast_nonneg _
    dsimp [m]; nlinarith
  have hfi : Integrable f μ := by
    have mf : Measurable f := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurableHits
    apply Integrable.mono' (integrable_const (n:ℝ)) mf.aestronglyMeasurable
    exact ae_of_all _ (fun d => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f d from Nat.cast_nonneg _)]; exact up d)
  constructor
  · simpa [expected,μ,f] using integral_mono (μ:=μ) (integrable_const ((1/m)*(n:ℝ))) hfi lo
  · simpa [expected,μ,f] using integral_mono (μ:=μ) hfi (integrable_const (n:ℝ)) up
