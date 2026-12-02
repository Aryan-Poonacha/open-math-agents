import OMAStatements.S_mo_198512

open Filter OMA.S_mo_198512
open scoped Topology

namespace JacobiAbscissa

theorem upper {s : ℂ} (hs : 1 < s.re) : ∃ z : ℂ, Tendsto (rect s) atTop (𝓝 z) := by
  let f := fun n : ℕ => 1 / (n : ℂ) ^ s
  have hf : Summable (fun n => ‖f n‖) := summable_norm_iff.mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  have ht : Summable (fun p : ℕ × ℕ => term s p.2 p.1) := by
    apply Summable.of_norm_bounded (hf.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    rintro ⟨n,m⟩
    unfold term
    split
    · rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;>
        simp [h, f, mul_comm] <;> positivity
    · simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  refine ⟨∑' p : ℕ × ℕ, term s p.2 p.1, ?_⟩
  have hprod : Tendsto (fun p : ℕ × ℕ => (Finset.range p.2, Finset.range p.1)) atTop atTop := by
    simp only [← prod_atTop_atTop_eq]
    apply Tendsto.prodMk
    · exact tendsto_finset_range.comp tendsto_snd
    · exact tendsto_finset_range.comp tendsto_fst
  have h := ht.hasSum.comp (tendsto_finsetProd_atTop.comp hprod)
  unfold rect
  simpa only [Finset.sum_product, Function.comp_def] using h

noncomputable def row (n m : ℕ) := (term 1 m n).re

theorem row_real (n m : ℕ) : row n m =
    if m.Coprime n ∧ m % 4 = 1 ∧ n % 4 = 1 then
      (jacobiSym (m : ℤ) n : ℝ) * ((1 / (m : ℝ)) * (1 / (n : ℝ))) else 0 := by
  unfold row term
  split
  · simp only [Complex.cpow_one]
    exact congrArg Complex.re (show (jacobiSym (m : ℤ) n : ℂ) * (1 / (m : ℂ) * (1 / (n : ℂ))) =
      (((jacobiSym (m : ℤ) n : ℝ) * (1 / (m : ℝ) * (1 / (n : ℝ))) : ℝ) : ℂ) by push_cast; rfl)
  · rfl

theorem row_nonneg (b m : ℕ) : 0 ≤ row (b^2) m := by
  rw [row_real]
  split
  · rw [jacobiSym.pow_right]
    push_cast
    positivity
  · simp

theorem progression (b k : ℕ) (hb : 0 < b) (hmod : b % 4 = 1) :
    row (b^2) (4*k*b^2+1) = 1 / ((4*(k:ℝ)*b^2+1) * b^2) := by
  have hn : (b^2) % 4 = 1 := by rw [Nat.pow_mod, hmod]
  have hc : (4*k*b^2+1).Coprime (b^2) := (Nat.coprime_mul_right_add_left 1 (b^2) (4*k)).mpr (Nat.coprime_one_left _)
  have hmb : (4*k*b^2+1) % 4 = 1 := by simp [Nat.mul_assoc]
  have hcb : (4*k*b^2+1).Coprime b := hc.coprime_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0))
  have hh : jacobiSym ((4*k*b^2+1 : ℕ) : ℤ) (b^2) = 1 := by
    rw [jacobiSym.pow_right, jacobiSym.sq_one]
    simpa [Int.gcd, hcb.gcd_eq_one]
  rw [row_real, if_pos ⟨hc,hmb,hn⟩, hh]
  push_cast
  simp [mul_inv_rev, mul_comm]

theorem row_diverges (b : ℕ) (hb : 0 < b) (hmod : b % 4 = 1) : ¬ Summable (row (b^2)) := by
  intro h
  let c : ℝ := (4 * (b:ℝ)^2 + 1) * (b:ℝ)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have inj : Function.Injective (fun k : ℕ => 4*k*b^2+1) := by
    intro i j h'
    dsimp at h'
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4) (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < b^2) (by omega))
  have hh := (h.comp_injective inj).mul_left c
  have sm : Summable (fun k : ℕ => 1 / ((k+1 : ℕ) : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hh
    intro k
    change _ ≤ c * row (b^2) (4*k*b^2+1)
    rw [progression b k hb hmod]
    push_cast
    have h1 : 0 < 4*(k:ℝ)*b^2+1 := by positivity
    have h2 : 0 < (b:ℝ)^2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    dsimp [c]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h2.le]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp sm)

theorem noLimit : ¬ ∃ z : ℂ, Tendsto (rect 1) atTop (𝓝 z) := by
  rintro ⟨z,h⟩
  obtain ⟨p,hp⟩ := eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds z (by norm_num : (0:ℝ) < 1)))
  let b := 4*p.2 + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hn : p.2 ≤ b^2 := by dsimp [b]; nlinarith only [Nat.zero_le (p.2^2)]
  apply row_diverges b hb (by simp [b])
  apply summable_of_sum_range_le (row_nonneg b) (c := 2)
  intro M
  let K := max M p.1
  have hrow : (∑ m ∈ Finset.range K, term 1 m (b^2)) =
       rect 1 (K,b^2+1) - rect 1 (K,b^2) := by simp [rect, Finset.sum_range_succ]
  have h1 := hp (K,b^2+1) (show p ≤ (K,b^2+1) from ⟨le_max_right _ _, by omega⟩)
  have h2 := hp (K,b^2) (show p ≤ (K,b^2) from ⟨le_max_right _ _, hn⟩)
  change dist _ z < 1 at h1 h2
  have hh := dist_triangle (rect 1 (K,b^2+1)) z (rect 1 (K,b^2))
  rw [dist_comm z] at hh
  have hnorm : ‖rect 1 (K,b^2+1) - rect 1 (K,b^2)‖ ≤ 2 := by
    rw [← dist_eq_norm]; linarith
  calc
    _ ≤ ∑ m ∈ Finset.range K, row (b^2) m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) (fun i _ _ => row_nonneg b i)
    _ = (∑ m ∈ Finset.range K, term 1 m (b^2)).re := by simp [row]
    _ ≤ _ := (Complex.re_le_norm _).trans (hrow ▸ hnorm)

end JacobiAbscissa

theorem OMA.solution : type_of% @OMA.S_mo_198512.main := by
  refine ⟨fun s hs => JacobiAbscissa.upper hs, ?_⟩
  intro σ h
  by_contra! hc
  exact JacobiAbscissa.noLimit (h 1 (by simpa using hc))
