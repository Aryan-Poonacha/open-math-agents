import OMAStatements.S_mo_304640

open MeasureTheory Filter Set
open scoped Topology BigOperators MeasureTheory
open OMA.S_mo_304640

namespace RandomHalfspaceProof

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ}

def dot (x z : Fin d → ℝ) := ∑ j, x j * z j

noncomputable def code (n : ℕ) (z : Fin d → ℝ) (j : Fin d) : ℤ := ⌊(n : ℝ) * z j⌋

def patch (n : ℕ) (a : Fin d → ℤ) (t : ℝ) : Set (Fin d → ℝ) :=
  {x | (∑ j, x j * (a j : ℝ)) ≤ n * t + ∑ j, |x j|}

theorem patch_meas (n : ℕ) (a : Fin d → ℤ) (t : ℝ) :
    MeasurableSet (patch n a t) := by
  apply measurableSet_le <;> fun_prop

theorem approx_meas (n : ℕ) (t : ℝ) {Z W : Ω → Fin d → ℝ}
    (hW : Measurable W) (hZ : Measurable Z) :
    MeasurableSet {w | W w ∈ patch n (code n (Z w)) t} := by
  simp only [patch, code, Set.mem_ofPred_eq]
  apply measurableSet_le <;> fun_prop

theorem code_meas (n : ℕ) : Measurable (code (d := d) n) := by
  unfold code
  fun_prop

theorem eventually_patch (x z : Fin d → ℝ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ∈ patch n (code n z) t ↔ dot x z ≤ t := by
  let L := ∑ j, |x j|
  have err (n : ℕ) : |(∑ j, x j * (code n z j : ℝ)) - (n : ℝ) * dot x z| ≤ L := by
    rw [dot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h₁ := Int.floor_le ((n : ℝ) * z j)
    have h₂ := Int.lt_floor_add_one ((n : ℝ) * z j)
    rw [show x j * (code n z j : ℝ) - (n : ℝ) * (x j * z j) =
        x j * ((code n z j : ℝ) - (n : ℝ) * z j) by ring, abs_mul]
    have h : |(code n z j : ℝ) - (n : ℝ) * z j| ≤ 1 := by
      unfold code
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (x j))
  by_cases h : dot x z ≤ t
  · apply Eventually.of_forall
    intro n
    refine iff_of_true ?_ h
    have H := (abs_le.mp (err n)).2
    have hn := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    change _ ≤ (n : ℝ) * t + L
    linarith
  · have ht : 0 < dot x z - t := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * L / (dot x z - t))
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
    have H := (abs_le.mp (err n)).1
    have hn'' := (div_lt_iff₀ ht).mp (hk.trans_le hn')
    refine iff_of_false (fun hh => ?_) h
    change _ ≤ (n : ℝ) * t + L at hh
    linarith

noncomputable abbrev ind (s : Set Ω) := s.indicator (fun _ => (1 : ℝ))

theorem local_eq (hm : m ≤ mΩ) {D S T : Set Ω} (hD : MeasurableSet[m] D)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (he : ∀ w ∈ D, w ∈ S ↔ w ∈ T) :
    ∀ᵐ w ∂μ, w ∈ D → condProb μ m S w = condProb μ m T w := by
  apply (ae_restrict_iff' (hm _ hD)).mp
  have h : ind S =ᵐ[μ.restrict D] ind T := by
    apply (ae_restrict_iff' (hm _ hD)).mpr
    apply Eventually.of_forall
    intro w hw
    by_cases ht : w ∈ T
    · simp [ind, ht, (he w hw).mpr ht]
    · simp [ind, ht, mt (he w hw).mp ht]
  exact (condExp_restrict_ae_eq_restrict hm hD ((integrable_const (1 : ℝ)).indicator hS)).symm.trans
    ((condExp_congr_ae h).trans (condExp_restrict_ae_eq_restrict hm hD
      ((integrable_const (1 : ℝ)).indicator hT)))

theorem limit_prob (hm : m ≤ mΩ) (S : ℕ → Set Ω) (T : Set Ω)
    (hs : ∀ n, MeasurableSet (S n))
    (hc : ∀ w, ∀ᶠ n in atTop, w ∈ S n ↔ w ∈ T) :
    TendstoInMeasure μ (fun n => condProb μ m (S n)) atTop (condProb μ m T) := by
  apply TendstoInMeasure.congr (fun n => (condExp_ae_eq_condExpL1 hm (ind (S n))).symm)
    (condExp_ae_eq_condExpL1 hm (ind T)).symm
  apply tendstoInMeasure_of_tendsto_Lp
  apply tendsto_condExpL1_of_dominated_convergence hm (fun _ => (1 : ℝ))
  · exact fun n => (measurable_const.indicator (hs n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ S n <;> simp [ind, hw]
  · apply Eventually.of_forall
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [hc w] with n hn
    by_cases ht : w ∈ T
    · simp [ind, ht, hn.mpr ht]
    · simp [ind, ht, mt hn.mp ht]

end RandomHalfspaceProof

open RandomHalfspaceProof

theorem OMA.solution : type_of% @OMA.S_mo_304640.main := by
  classical
  intro Ω m mΩ μ hμ hm d X Y hX hY
  refine ⟨{B | MeasurableSet B}, fun _ h => h, ?_⟩
  intro Z hZ t h _ hb
  let A (W : Ω → Fin d → ℝ) (n : ℕ) := {w | W w ∈ patch n (code n (Z w)) t}
  let T (W : Ω → Fin d → ℝ) := {w | dot (W w) (Z w) ≤ t}
  have hZ' := hZ.mono hm le_rfl
  have hA {W} (hW : Measurable W) (n : ℕ) : MeasurableSet (A W n) :=
    approx_meas n t hW hZ'
  have cv {W} (hW : Measurable W) :
      TendstoInMeasure μ (fun n => condProb μ m (A W n)) atTop (condProb μ m (T W)) :=
    limit_prob hm _ _ (hA hW) (fun w => eventually_patch (W w) (Z w) t)
  have bounds (n : ℕ) : ∀ᵐ w ∂μ,
      |condProb μ m (A X n) w - condProb μ m (A Y n) w| ≤ h w := by
    have cell (a : Fin d → ℤ) : MeasurableSet[m] {w | code n (Z w) = a} :=
      ((code_meas n).comp hZ) (measurableSet_singleton a)
    have localize {W} (hW : Measurable W) (a : Fin d → ℤ) :=
      local_eq (μ := μ) hm (cell a) (hA hW n) (hW (patch_meas n a t))
        (fun w (hw : code n (Z w) = a) => by change _ ∈ patch n _ _ ↔ _ ∈ patch n _ _; rw [hw])
    filter_upwards [ae_all_iff.mpr (localize hX), ae_all_iff.mpr (localize hY),
      ae_all_iff.mpr (fun a => hb (patch n a t) (patch_meas n a t))] with w hx hy H
    rw [hx _ rfl, hy _ rfl]
    exact H _
  obtain ⟨ns, hn, hx⟩ := (cv hX).exists_seq_tendsto_ae'
  obtain ⟨ms, hm', hy⟩ := ((cv hY).comp hn).exists_seq_tendsto_ae'
  filter_upwards [hx, hy, ae_all_iff.mpr bounds] with w hx' hy' hw
  exact le_of_tendsto' (((hx'.comp hm').sub hy').abs) (fun k => hw _)
