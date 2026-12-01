import OMAStatements.S_mo_476803
open Metric MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  classical
  intro n hn E instN instS instF hdim C hC hk
  obtain ⟨S, hc, hcover⟩ := hk 0 1 zero_lt_one
  borelize E
  let μ : Measure E := Measure.addHaar
  let m := μ (closedBall (0:E) 1)
  have hm : m ≠ 0 := (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hf : m ≠ ⊤ := measure_closedBall_lt_top.ne
  have hbound : (2:ENNReal)^n * m ≤ (S.card:ENNReal) * m := calc
    _ = μ (closedBall 0 (2*1)) := by
      rw [Measure.addHaar_closedBall_mul_of_pos μ (0:E) (show (0:ℝ)<2 by norm_num) 1, hdim]
      simp [m, ENNReal.ofReal_pow]
    _ ≤ μ (⋃ s ∈ S, closedBall s 1) := measure_mono hcover
    _ ≤ ∑ s ∈ S, μ (closedBall s 1) := measure_biUnion_finset_le _ _
    _ = _ := by simp [Measure.addHaar_closedBall_center μ, m]
  have hd := (ENNReal.mul_le_mul_iff_left hm hf).mp hbound
  have hd' : 2^n ≤ S.card := by exact_mod_cast hd
  intro x r hr
  let center (b : Fin n → Bool) (i : Fin n) := x i + (if b i then r else -r)
  refine ⟨Finset.univ.image center, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2^n := by simp
      _ ≤ _ := hd'.trans hc
  · intro y hy
    let b (i : Fin n) := decide (x i ≤ y i)
    refine mem_iUnion₂.mpr ⟨center b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have hi := (dist_pi_le_iff (show 0 ≤ 2*r by positivity)).mp (mem_closedBall.mp hy) i
    rw [Real.dist_eq, abs_le] at hi ⊢
    by_cases hh : x i ≤ y i
    · simp only [center,b,decide_eq_true hh,ite_true]
      constructor <;> linarith [hi.1, hi.2]
    · simp only [center,b,decide_eq_false hh,Bool.false_eq_true,ite_false]
      constructor <;> linarith [hi.1, hi.2]
