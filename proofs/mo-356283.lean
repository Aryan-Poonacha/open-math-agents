import OMAStatements.S_mo_356283

open Filter MeasureTheory Topology

namespace OMA.P_mo_356283

/-- The Hilbert space of square summable real sequences. -/
abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

/-- The coordinate unit vectors. -/
noncomputable def e (n : ℕ) : H := lp.single 2 n (1 : ℝ)

theorem e_dist {i j : ℕ} (hij : i ≠ j) : 1 ≤ dist (e i) (e j) := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e i - e j) i
  rw [dist_eq_norm]
  have h2 : (e i - e j) i = 1 := by
    have h3 : (e i : ∀ _ : ℕ, ℝ) i = 1 :=
      lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ)
    have h4 : (e j : ∀ _ : ℕ, ℝ) i = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ) hij
    rw [lp.coeFn_sub, Pi.sub_apply, h3, h4, sub_zero]
  rw [h2, norm_one] at h
  exact h

theorem sep : TopologicalSpace.SeparableSpace H := by
  have h1 : TopologicalSpace.IsSeparable (Set.range e) := (Set.countable_range e).isSeparable
  have h2 := (h1.span (R := ℝ)).closure
  have h3 : closure (Submodule.span ℝ (Set.range e) : Set H) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => ?_
    have hs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f
    refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h4 : lp.single 2 i (f i) = (f i) • e i := by
      rw [e, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [h4]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [h3] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp h2

/-- The array: every member of row `n` is `e n / n`. -/
noncomputable def W (n : ℕ) (_ : Fin n) (_ : Unit) : H := (1 / (n : ℝ)) • e n

theorem W_sum {n : ℕ} (hn : 1 ≤ n) (ω : Unit) : ∑ j : Fin n, W n j ω = e n := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hn0, one_smul]

end OMA.P_mo_356283

open OMA.P_mo_356283 in
theorem OMA.solution : type_of% @OMA.S_mo_356283.main := by
  intro h
  have := sep
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨K, hK, hKn⟩ := h H Unit (Measure.dirac ()) W
    (fun n j => measurable_const)
    (fun n j => integrable_const (‖(1 / (n : ℝ)) • e n‖ ^ 2))
    (fun n k d t u _ => rfl)
    ⟨1, by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [W_sum hn]
      rw [integral_const]
      simp [e, lp.norm_single]⟩
    (1 / 2) (by norm_num)
  have hmem : ∀ n, 1 ≤ n → e n ∈ K := by
    intro n hn
    by_contra hnot
    have h1 := hKn n
    have h2 : {ω : Unit | (∑ j : Fin n, W n j ω) ∉ K} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      show (∑ j : Fin n, W n j ω) ∉ K
      rw [W_sum hn]
      exact hnot
    rw [h2, measure_univ] at h1
    norm_num at h1
  obtain ⟨a, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => e (n + 1))
    (fun n => hmem (n + 1) (by omega))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  have h3 : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h4 := e_dist (show φ N + 1 ≠ φ (N + 1) + 1 by omega)
  have h5 := dist_triangle_right (e (φ N + 1)) (e (φ (N + 1) + 1)) a
  simp only [Function.comp_apply] at h1 h2
  linarith
