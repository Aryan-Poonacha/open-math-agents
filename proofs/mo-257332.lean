import OMAStatements.S_mo_257332

open Set Cardinal MeasureTheory
open scoped Cardinal NNReal

namespace Antidiagonal

abbrev U := Set.Icc (0 : ℝ) 1

lemma some_nonborel : ∃ A : Set U, ¬MeasurableSet A := by
  classical
  by_contra! hall
  obtain ⟨b, hbc, hb⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := U)
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum
    ((Cardinal.le_aleph0_iff_set_countable.mpr hbc).trans Cardinal.aleph0_le_continuum)
  have inj : Function.Injective (fun A : Set U =>
      (⟨A, (show @MeasurableSet U (MeasurableSpace.generateFrom b) A by rw [← hb]; exact hall A)⟩ :
        {A : Set U // @MeasurableSet U (MeasurableSpace.generateFrom b) A})) :=
    fun _ _ h => congrArg Subtype.val h
  have hc := (Cardinal.mk_le_of_injective inj).trans h
  rw [Cardinal.mk_set, show Cardinal.mk U = 𝔠 from Cardinal.mk_Icc_real zero_lt_one] at hc
  exact (Cardinal.cantor 𝔠).not_ge hc

noncomputable def test (A : Set U) (x : Fin 2 → ℝ≥0) : ℝ≥0 := by
  classical
  exact if 1 < (x 0 : ℝ) + x 1 ∨ ((x 0 : ℝ) + x 1 = 1 ∧ (x 0 : ℝ) ∈ Subtype.val '' A)
    then 1 else 0

lemma test_mono (A : Set U) : Monotone (test A) := by
  classical
  intro x y hxy
  have h0 : (x 0 : ℝ) ≤ y 0 := hxy 0
  have h1 : (x 1 : ℝ) ≤ y 1 := hxy 1
  unfold test
  split_ifs with hx hy hy
  · rfl
  · exfalso
    apply hy
    rcases hx with h | ⟨hx,hA⟩
    · left; linarith
    · by_cases hy' : 1 < (y 0 : ℝ) + y 1
      · exact Or.inl hy'
      · right
        exact ⟨by linarith, (show (y 0 : ℝ) = x 0 by linarith) ▸ hA⟩
  · norm_num
  · rfl

def diagonal (u : U) : Fin 2 → ℝ≥0 :=
  ![⟨u.val, u.property.1⟩, ⟨1-u.val, sub_nonneg.mpr u.property.2⟩]

lemma diagonal_meas : Measurable diagonal := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> dsimp [diagonal] <;> fun_prop

lemma pullback (A : Set U) : (fun u => test A (diagonal u)) ⁻¹' {1} = A := by
  classical
  ext u
  have hadd : u.val + (1 - u.val) = 1 := by ring
  change (if 1 < u.val + (1 - u.val) ∨ (u.val + (1 - u.val) = 1 ∧ u.val ∈ Subtype.val '' A)
    then (1 : ℝ≥0) else 0) = 1 ↔ u ∈ A
  simp [hadd, u.property.1, u.property.2]

end Antidiagonal

theorem OMA.solution : type_of% @OMA.S_mo_257332.main := by
  intro h
  obtain ⟨A,hA⟩ := Antidiagonal.some_nonborel
  have hm := (h 2 (Antidiagonal.test A) (Antidiagonal.test_mono A)).comp Antidiagonal.diagonal_meas
  apply hA
  rw [← Antidiagonal.pullback A]
  exact hm (measurableSet_singleton 1)
