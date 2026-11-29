import OMAStatements.S_mo_436034

namespace OMA.P_mo_436034

/-- Under the density hypothesis, every late block `(4n, 5n]` visits `[a, b)`. -/
theorem block (a b : ℝ) (hab : a < b)
    (hT : Filter.Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter
        (fun k => a ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < b)).card : ℝ) / n)
      Filter.atTop (nhds (b - a))) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∃ k, 4 * n < k ∧ k ≤ 5 * n ∧
      a ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < b := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ m, c m = ((Finset.Icc 1 m).filter
      (fun k => a ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < b)).card :=
    ⟨_, fun _ => rfl⟩
  have hT' : Filter.Tendsto (fun n : ℕ => (c n : ℝ) / n) Filter.atTop (nhds (b - a)) := by
    have e : (fun n : ℕ => (c n : ℝ) / n) = fun n : ℕ => (((Finset.Icc 1 n).filter
        (fun k => a ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < b)).card : ℝ) / n :=
      funext fun n => by rw [hc]
    rw [e]
    exact hT
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT' ((b - a) / 9) (by linarith)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have h5 := hN (5 * n) (by omega)
  have h4 := hN (4 * n) (by omega)
  rw [Real.dist_eq, abs_lt] at h5 h4
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h5pos : (0 : ℝ) < ((5 * n : ℕ) : ℝ) := by push_cast; linarith
  have h4pos : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by push_cast; linarith
  have e5 : (b - a - (b - a) / 9) * ((5 * n : ℕ) : ℝ) < (c (5 * n) : ℝ) :=
    (lt_div_iff₀ h5pos).mp (by linarith [h5.1])
  have e4 : (c (4 * n) : ℝ) < (b - a + (b - a) / 9) * ((4 * n : ℕ) : ℝ) :=
    (div_lt_iff₀ h4pos).mp (by linarith [h4.2])
  push_cast at e5 e4
  have hlt : c (4 * n) < c (5 * n) := by
    have : (c (4 * n) : ℝ) < (c (5 * n) : ℝ) := by nlinarith
    exact_mod_cast this
  rw [hc, hc] at hlt
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  refine absurd (Finset.card_le_card ?_) (not_le.mpr hlt)
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  refine ⟨⟨hk.1.1, ?_⟩, hk.2⟩
  by_contra hk4
  exact hcon k (by omega) hk.1.2 hk.2.1 hk.2.2

/-- Increments of the harmonic sums. -/
theorem harm_diff (i d : ℕ) : 0 ≤ (harmonic (i + d) : ℝ) - harmonic i ∧
    (harmonic (i + d) : ℝ) - harmonic i ≤ d / ((i : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : (harmonic (i + (d + 1)) : ℝ) = (harmonic (i + d) : ℝ) + 1 / ((i : ℝ) + d + 1) := by
      rw [← add_assoc, harmonic_succ]
      push_cast
      ring
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : 0 ≤ 1 / ((i : ℝ) + d + 1) := by positivity
    have h2 : 1 / ((i : ℝ) + d + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h3 : ((d + 1 : ℕ) : ℝ) / ((i : ℝ) + 1) = d / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 1) := by
      push_cast
      ring
    rw [hs, h3]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

/-- Inside a block `(4n, 5n]` the harmonic sums move by at most `1/4`. -/
theorem block_diff (n i j : ℕ) (hi : 4 * n < i) (hij : i ≤ j) (hj : j ≤ 5 * n) :
    0 ≤ (harmonic j : ℝ) - harmonic i ∧ (harmonic j : ℝ) - harmonic i ≤ 1 / 4 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have h := harm_diff i d
  refine ⟨h.1, h.2.trans ?_⟩
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have : (4 * d : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : 4 * d ≤ i + 1)
  linarith

theorem no_int_neg (m : ℤ) (h1 : (-1 : ℝ) < m) (h2 : (m : ℝ) < 0) : False := by
  have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
  have h4 : m < 0 := by exact_mod_cast h2
  omega

theorem no_int_pos (m : ℤ) (h1 : (0 : ℝ) < m) (h2 : (m : ℝ) < 1) : False := by
  have h3 : (0 : ℤ) < m := by exact_mod_cast h1
  have h4 : m < 1 := by exact_mod_cast h2
  omega

end OMA.P_mo_436034

open OMA.P_mo_436034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436034.main) := by
  intro hmain
  obtain ⟨N1, hN1⟩ := block 0 (1 / 8) (by norm_num) (hmain 0 (1 / 8) le_rfl (by norm_num)
    (by norm_num))
  obtain ⟨N2, hN2⟩ := block (1 / 2) (5 / 8) (by norm_num) (hmain (1 / 2) (5 / 8) (by norm_num)
    (by norm_num) (by norm_num))
  obtain ⟨k1, hk1a, hk1b, hx0, hx1⟩ := hN1 (max N1 N2) (le_max_left _ _)
  obtain ⟨k2, hk2a, hk2b, hy0, hy1⟩ := hN2 (max N1 N2) (le_max_right _ _)
  have f1 := Int.floor_add_fract (harmonic k1 : ℝ)
  have f2 := Int.floor_add_fract (harmonic k2 : ℝ)
  rcases le_total k1 k2 with h | h
  · have hd := block_diff (max N1 N2) k1 k2 hk1a h hk2b
    refine no_int_neg (⌊(harmonic k2 : ℝ)⌋ - ⌊(harmonic k1 : ℝ)⌋) ?_ ?_
    · push_cast
      linarith [hd.1]
    · push_cast
      linarith [hd.2]
  · have hd := block_diff (max N1 N2) k2 k1 hk2a h hk1b
    refine no_int_pos (⌊(harmonic k1 : ℝ)⌋ - ⌊(harmonic k2 : ℝ)⌋) ?_ ?_
    · push_cast
      linarith [hd.1]
    · push_cast
      linarith [hd.2]
