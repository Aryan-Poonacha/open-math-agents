import OMAStatements.S_oeis_a338751

namespace OMA.Sol_oeis_a338751

open Filter

/-- The comment's two inequalities for the primes `p < q < r < s`. -/
def Good (p q r s : ℕ) : Prop :=
  let g1 : ℤ := q - p
  let g2 : ℤ := r - q
  let g3 : ℤ := s - r
  g1 * (g2 + g3) < q ∧ (g1 + g2) * g3 < r

/-- Bertrand's postulate for consecutive primes: `p_(n+1) ≤ 2 p_n`. -/
theorem nth_succ_le_two_mul (n : ℕ) : Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  obtain ⟨a, ha, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) hp.ne_zero
  by_contra h
  have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := n) (a := a) (by omega) ha
  omega

/-- Cramér's conjecture forces the two inequalities for all large indices. -/
theorem eventually_good (hC : OMA.S_oeis_a338751.CramerConjecture) :
    ∀ᶠ n in atTop, Good (Nat.nth Nat.Prime n) (Nat.nth Nat.Prime (n + 1))
      (Nat.nth Nat.Prime (n + 2)) (Nat.nth Nat.Prime (n + 3)) := by
  obtain ⟨c, hc, hcw⟩ := hC.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcw.bound
  have hmono : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have hT : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime (n + 2) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp (tendsto_add_atTop_nat 2))
  have hε : (0 : ℝ) < 1 / (8 * c ^ 2) := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 4)).def hε
  filter_upwards [hT.eventually hlo, eventually_ge_atTop N] with n h1 hn
  have two_le : ∀ k, (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := fun k => by
    exact_mod_cast (Nat.prime_nth_prime k).two_le
  have mono : ∀ k l, k ≤ l → (Nat.nth Nat.Prime k : ℝ) ≤ (Nat.nth Nat.Prime l : ℝ) :=
    fun k l h => by exact_mod_cast hmono h
  set p : ℝ := (Nat.nth Nat.Prime n : ℝ) with hp
  set q : ℝ := (Nat.nth Nat.Prime (n + 1) : ℝ) with hq
  set r : ℝ := (Nat.nth Nat.Prime (n + 2) : ℝ) with hr
  set s : ℝ := (Nat.nth Nat.Prime (n + 3) : ℝ) with hs
  have hpq : p ≤ q := mono _ _ (by omega)
  have hqr : q ≤ r := mono _ _ (by omega)
  have hrs : r ≤ s := mono _ _ (by omega)
  have hp2 : 2 ≤ p := two_le n
  have hrq : r ≤ 2 * q := by
    have := nth_succ_le_two_mul (n + 1)
    rw [hr, hq]
    exact_mod_cast this
  set L : ℝ := Real.log r with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  -- each gap is at most `c * L ^ 2`
  have gap : ∀ k, N ≤ k → k ≤ n + 2 →
      (Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k ≤ c * L ^ 2 := by
    intro k hk hk2
    have h := hN k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log (Nat.nth Nat.Prime k : ℝ)))] at h
    have hlk0 : 0 ≤ Real.log (Nat.nth Nat.Prime k : ℝ) := Real.log_nonneg (by linarith [two_le k])
    have hlk : Real.log (Nat.nth Nat.Prime k : ℝ) ≤ L :=
      Real.log_le_log (by linarith [two_le k]) (mono _ _ hk2)
    have : Real.log (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlk0 hlk 2
    have := le_abs_self ((Nat.nth Nat.Prime (k + 1) : ℝ) - Nat.nth Nat.Prime k)
    nlinarith
  have ga : q - p ≤ c * L ^ 2 := gap n hn (by omega)
  have gb : r - q ≤ c * L ^ 2 := gap (n + 1) (by omega) (by omega)
  have gd : s - r ≤ c * L ^ 2 := gap (n + 2) (by omega) le_rfl
  have hr0 : 0 < r := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (by positivity), abs_of_pos hr0] at h1
  -- `2 * (c * L ^ 2) ^ 2 ≤ r / 4`
  have hM : 2 * (c * L ^ 2) ^ 2 ≤ r / 4 := by
    have : L ^ 4 ≤ 1 / (8 * c ^ 2) * r := h1
    have h8 : 0 < 8 * c ^ 2 := by positivity
    have : 8 * c ^ 2 * L ^ 4 ≤ r := by
      have := mul_le_mul_of_nonneg_left this h8.le
      rwa [← mul_assoc, mul_one_div_cancel h8.ne', one_mul] at this
    nlinarith
  have hM0 : 0 ≤ c * L ^ 2 := by positivity
  have hA : (q - p) * ((r - q) + (s - r)) ≤ (c * L ^ 2) * (2 * (c * L ^ 2)) :=
    mul_le_mul ga (by linarith) (by linarith) hM0
  have hB : ((q - p) + (r - q)) * (s - r) ≤ (2 * (c * L ^ 2)) * (c * L ^ 2) :=
    mul_le_mul (by linarith) gd (by linarith) (by linarith)
  unfold Good
  constructor
  · have : (((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n) *
        (((Nat.nth Nat.Prime (n + 2) : ℤ) - Nat.nth Nat.Prime (n + 1)) +
          ((Nat.nth Nat.Prime (n + 3) : ℤ) - Nat.nth Nat.Prime (n + 2))) : ℝ) <
        ((Nat.nth Nat.Prime (n + 1) : ℤ) : ℝ) := by
      push_cast
      rw [← hp, ← hq, ← hr, ← hs]
      nlinarith
    exact_mod_cast this
  · have : (((((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n) +
        ((Nat.nth Nat.Prime (n + 2) : ℤ) - Nat.nth Nat.Prime (n + 1))) *
          ((Nat.nth Nat.Prime (n + 3) : ℤ) - Nat.nth Nat.Prime (n + 2))) : ℝ) <
        ((Nat.nth Nat.Prime (n + 2) : ℤ) : ℝ) := by
      push_cast
      rw [← hp, ← hq, ← hr, ← hs]
      nlinarith
    exact_mod_cast this

end OMA.Sol_oeis_a338751

theorem OMA.solution : type_of% @OMA.S_oeis_a338751.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p q r s -
    refine ⟨by ring, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨(q : ℤ) - s - p, by ring⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨(r : ℤ) - s - p, by ring⟩
  · intro hC
    have hev := OMA.Sol_oeis_a338751.eventually_good hC
    rw [← Nat.cofinite_eq_atTop] at hev
    refine ((Filter.eventually_cofinite.mp hev).image (Nat.nth Nat.Prime)).subset ?_
    rintro x ⟨q, r, s, ⟨n, rfl, rfl, rfl, rfl⟩, h⟩
    exact ⟨n, h, rfl⟩
  · rintro p q r s ⟨n, rfl, rfl, rfl, rfl⟩
    intro g1 g2 g3 hX hY
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have h01 : (Nat.nth Nat.Prime n : ℤ) < Nat.nth Nat.Prime (n + 1) := by
      exact_mod_cast hmono (by omega)
    have h12 : (Nat.nth Nat.Prime (n + 1) : ℤ) < Nat.nth Nat.Prime (n + 2) := by
      exact_mod_cast hmono (by omega)
    have h23 : (Nat.nth Nat.Prime (n + 2) : ℤ) < Nat.nth Nat.Prime (n + 3) := by
      exact_mod_cast hmono (by omega)
    have hg1 : 0 < g1 := by simp only [g1]; linarith
    have hg2 : 0 < g2 := by simp only [g2]; linarith
    have hg3 : 0 < g3 := by simp only [g3]; linarith
    have hmodq : (Nat.nth Nat.Prime n : ℤ) * Nat.nth Nat.Prime (n + 3) %
        Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime (n + 1) - g1 * (g2 + g3) := by
      rw [show (Nat.nth Nat.Prime n : ℤ) * Nat.nth Nat.Prime (n + 3) =
          (Nat.nth Nat.Prime (n + 1) - g1 * (g2 + g3)) + Nat.nth Nat.Prime (n + 1) *
            (Nat.nth Nat.Prime (n + 3) - Nat.nth Nat.Prime (n + 1) + Nat.nth Nat.Prime n - 1) by
          simp only [g1, g2, g3]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith)
          (by have := mul_pos hg1 (add_pos hg2 hg3); linarith)]
    have hmodr : (Nat.nth Nat.Prime n : ℤ) * Nat.nth Nat.Prime (n + 3) %
        Nat.nth Nat.Prime (n + 2) = Nat.nth Nat.Prime (n + 2) - (g1 + g2) * g3 := by
      rw [show (Nat.nth Nat.Prime n : ℤ) * Nat.nth Nat.Prime (n + 3) =
          (Nat.nth Nat.Prime (n + 2) - (g1 + g2) * g3) + Nat.nth Nat.Prime (n + 2) *
            (Nat.nth Nat.Prime (n + 3) - Nat.nth Nat.Prime (n + 2) + Nat.nth Nat.Prime n - 1) by
          simp only [g1, g2, g3]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith)
          (by have := mul_pos (add_pos hg1 hg2) hg3; linarith)]
    have hdiff : (Nat.nth Nat.Prime (n + 2) - (g1 + g2) * g3) -
        (Nat.nth Nat.Prime (n + 1) - g1 * (g2 + g3)) = g2 * (g1 - g3 + 1) := by
      simp only [g1, g2, g3]; ring
    refine ⟨by rw [hmodq, hmodr], hdiff, ?_⟩
    intro h2 h3
    rw [hmodq, hmodr, hdiff, h2, h3]
    ring
