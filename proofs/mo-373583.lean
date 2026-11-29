import OMAStatements.S_mo_373583

namespace OMA.P_mo_373583

open Polynomial

/-- A cyclic arrangement of representatives of all projective points is impossible when a prime
divides both `q - 1` and `r`. -/
theorem core (K : Type) [Field K] [Fintype K] (r n : ℕ) [NeZero n] (g : ZMod n → Fin r → K)
    (hn : n = ∑ k ∈ Finset.range r, Fintype.card K ^ k)
    (hg0 : ∀ j, g j ≠ 0)
    (hinj : ∀ (j j' : ZMod n) (c : K), g j = c • g j' → j = j')
    (hsurj : ∀ v : Fin r → K, v ≠ 0 → ∃ (j : ZMod n) (c : K), v = c • g j)
    (hcyc : ∀ x : ZMod n → K, ∑ j, x j • g j = 0 → ∑ j, x (j - 1) • g j = 0)
    (l : ℕ) (hl : l.Prime) (hlq : l ∣ Fintype.card K - 1) (hlr : l ∣ r) : False := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  -- the syndrome map and the shift
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ZMod n → K) →ₗ[K] (Fin r → K), ∀ x, Φ x = ∑ j, x j • g j :=
    ⟨Fintype.linearCombination K g, fun x => Fintype.linearCombination_apply K g x⟩
  obtain ⟨S, hS⟩ : ∃ S : (ZMod n → K) →ₗ[K] (ZMod n → K), ∀ x j, S x j = x (j - 1) :=
    ⟨LinearMap.funLeft K K (fun j : ZMod n => j - 1), fun x j => rfl⟩
  have hΦsingle : ∀ (j : ZMod n) (c : K), Φ (Pi.single j c) = c • g j := by
    intro j c
    rw [hΦ, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, zero_smul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hΦcyc : ∀ x, Φ x = 0 → Φ (S x) = 0 := by
    intro x hx
    rw [hΦ] at hx ⊢
    have h1 := hcyc x hx
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by rw [hS]
  have hΦsurj : LinearMap.range Φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by rw [map_zero, hv]⟩
    · obtain ⟨j, c, hc⟩ := hsurj v hv
      exact ⟨Pi.single j c, by rw [hΦsingle, hc]⟩
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_rightInverse_of_surjective Φ hΦsurj
  -- the map induced by the shift on syndromes
  obtain ⟨T, hT⟩ : ∃ T : Module.End K (Fin r → K), ∀ x, T (Φ x) = Φ (S x) := by
    refine ⟨Φ ∘ₗ S ∘ₗ ρ, fun x => ?_⟩
    have h0 : Φ (ρ (Φ x)) = Φ x := LinearMap.congr_fun hρ (Φ x)
    have h1 : Φ (ρ (Φ x) - x) = 0 := by rw [map_sub, h0, sub_self]
    have h2 := hΦcyc _ h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    exact h2
  have hTg : ∀ j, T (g j) = g (j + 1) := by
    intro j
    have h1 : g j = Φ (Pi.single j 1) := by rw [hΦsingle, one_smul]
    have h2 : S (Pi.single j 1) = Pi.single (j + 1) 1 := by
      funext i
      rw [hS]
      simp only [Pi.single_apply, sub_eq_iff_eq_add]
    rw [h1, hT, h2, hΦsingle, one_smul]
  have hpow : ∀ (k : ℕ) (j : ZMod n), (T ^ k) (g j) = g (j + k) := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [pow_zero, Nat.cast_zero, add_zero]
      rfl
    | succ k ih =>
      intro j
      rw [pow_succ']
      show T ((T ^ k) (g j)) = g (j + ((k + 1 : ℕ) : ZMod n))
      rw [ih, hTg, Nat.cast_succ, add_assoc]
  have hTn : T ^ n = 1 := by
    refine LinearMap.ext fun v => ?_
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · obtain ⟨j, c, hc⟩ := hsurj v hv
      rw [hc, map_smul, hpow, ZMod.natCast_self, add_zero]
      rfl
  -- `l` divides `n`
  have hq1 : ((Fintype.card K : ℕ) : ZMod l) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (Fintype.card K - 1) l).mpr hlq
    rw [Nat.cast_sub hq.le, Nat.cast_one, sub_eq_zero] at h
    exact h
  have hln : l ∣ n := by
    rw [← ZMod.natCast_eq_zero_iff, hn, Nat.cast_sum]
    simp only [Nat.cast_pow, hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    exact (ZMod.natCast_eq_zero_iff r l).mpr hlr
  have hnpos : 0 < n := NeZero.pos n
  have hl2 : 2 ≤ l := hl.two_le
  obtain ⟨d, hd⟩ := hln
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have hdn : d < n := by
    rw [hd]
    nlinarith
  -- `A = T ^ d` has order dividing `l`, hence dividing `q - 1`
  have hAl : (T ^ d) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hd, hTn]
  obtain ⟨m, hm⟩ := hlq
  have hAq1 : (T ^ d) ^ (Fintype.card K - 1) = 1 := by rw [hm, pow_mul, hAl, one_pow]
  have hAq : (T ^ d) ^ Fintype.card K = T ^ d := by
    have h1 : Fintype.card K = (Fintype.card K - 1) + 1 := by omega
    rw [h1, pow_succ, hAq1, one_mul]
  have haeval : aeval (T ^ d) (X ^ Fintype.card K - X : K[X]) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_X, hAq, sub_self]
  have hdvd : minpoly K (T ^ d) ∣ (X ^ Fintype.card K - X : K[X]) := minpoly.dvd K _ haeval
  have hdeg : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K hq
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsplit : (X ^ Fintype.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, hdeg, Finset.card_val,
      Finset.card_univ]
  have hsplit' : (minpoly K (T ^ d)).Splits := hsplit.of_dvd hne hdvd
  have hnt : Nontrivial (Fin r → K) := ⟨⟨g 0, 0, hg0 0⟩⟩
  have hint : IsIntegral K (T ^ d) := Algebra.IsIntegral.isIntegral _
  obtain ⟨μ, hμ⟩ := hsplit'.exists_eval_eq_zero (minpoly.degree_pos hint).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hμ).exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hAv : (T ^ d) v = μ • v := hv.apply_eq_smul
  obtain ⟨j, c, hc⟩ := hsurj v hv0
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact hv0 hc
  rw [hc, map_smul, hpow, smul_comm] at hAv
  have h3 : g (j + d) = μ • g j := smul_right_injective (Fin r → K) hc0 hAv
  have h4 : j + (d : ZMod n) = j := hinj _ _ μ h3
  have h5 : (d : ZMod n) = 0 := by
    have := congrArg (fun z => z - j) h4
    simpa using this
  have h6 : n ∣ d := (ZMod.natCast_eq_zero_iff d n).mp h5
  have := Nat.le_of_dvd hdpos h6
  omega

end OMA.P_mo_373583

open OMA.P_mo_373583 in
theorem OMA.solution : type_of% @OMA.S_mo_373583.main := by
  intro K _ _ r n _ h hn h0 huniq hex
  obtain ⟨p, a, hcyc⟩ := hex
  refine Nat.coprime_of_dvd fun l hl hlq hlr => ?_
  refine core K r n (fun j => (a j : K) • h (p j)) hn ?_ ?_ ?_ hcyc l hl hlq hlr
  · intro j
    exact smul_ne_zero (Units.ne_zero _) (h0 _)
  · intro j j' c heq
    have heq' : (a j : K) • h (p j) = c • ((a j' : K) • h (p j')) := heq
    have h1 : h (p j) = ((a j : K)⁻¹ * (c * (a j' : K))) • h (p j') := by
      rw [mul_smul, mul_smul, ← heq', smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    have h2 : p j = p j' :=
      (huniq (h (p j)) (h0 _)).unique ⟨1, (one_smul K _).symm⟩ ⟨_, h1⟩
    exact p.injective h2
  · intro v hv
    obtain ⟨j0, ⟨c, hc⟩, -⟩ := huniq v hv
    refine ⟨p.symm j0, c * (a (p.symm j0) : K)⁻¹, ?_⟩
    show v = (c * (a (p.symm j0) : K)⁻¹) • ((a (p.symm j0) : K) • h (p (p.symm j0)))
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one, Equiv.apply_symm_apply]
    exact hc
