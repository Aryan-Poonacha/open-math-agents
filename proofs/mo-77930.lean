import OMAStatements.S_mo_77930

namespace OMA.P_mo_77930

open NumberField Polynomial

/-- The ramification step: if `a ∈ p \ p ^ 2` becomes a square `β ^ 2` upstairs, then `p` extends
into the square of every prime above it. -/
theorem ram (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : Ideal (𝓞 K)) [hp : p.IsPrime] (hp0 : p ≠ ⊥) (a : 𝓞 K) (hap : a ∈ p) (hap2 : a ∉ p ^ 2)
    (β : 𝓞 L) (hβ : β ^ 2 = algebraMap (𝓞 K) (𝓞 L) a) (P : Ideal (𝓞 L)) [hP : P.IsPrime]
    (hPp : P.comap (algebraMap (𝓞 K) (𝓞 L)) = p) :
    p.map (algebraMap (𝓞 K) (𝓞 L)) ≤ P ^ 2 := by
  have h1 : p ^ (1 + 1) < Ideal.span {a} ⊔ p ^ 2 := by
    refine lt_of_le_of_ne le_sup_right fun h => hap2 ?_
    have h2 : a ∈ Ideal.span {a} ⊔ p ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
    rw [← h] at h2
    exact h2
  have h2 : Ideal.span {a} ⊔ p ^ 2 ≤ p ^ 1 := by
    rw [pow_one]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hap) (Ideal.pow_le_self two_ne_zero)
  have hI : Ideal.span {a} ⊔ p ^ 2 = p := by
    have := Ideal.eq_prime_pow_of_succ_lt_of_le hp0 h1 h2
    rw [pow_one] at this
    exact this
  have hβP : β ∈ P := by
    refine hP.mem_of_pow_mem 2 ?_
    rw [hβ]
    have : a ∈ P.comap (algebraMap (𝓞 K) (𝓞 L)) := by rw [hPp]; exact hap
    exact this
  have hmapP : p.map (algebraMap (𝓞 K) (𝓞 L)) ≤ P := by
    rw [Ideal.map_le_iff_le_comap, hPp]
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [← hI] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  show algebraMap (𝓞 K) (𝓞 L) (r * a + z) ∈ P ^ 2
  rw [map_add, map_mul, ← hβ]
  refine add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hβP 2)) ?_
  have h3 : algebraMap (𝓞 K) (𝓞 L) z ∈ (p ^ 2).map (algebraMap (𝓞 K) (𝓞 L)) :=
    Ideal.mem_map_of_mem _ hz
  rw [Ideal.map_pow] at h3
  exact Ideal.pow_right_mono hmapP 2 h3

end OMA.P_mo_77930

open OMA.P_mo_77930 NumberField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_77930.main := by
  intro K _ _ p hp hp0
  have hlt : p ^ (1 + 1) < p ^ 1 := Ideal.pow_succ_lt_pow hp0 1
  rw [pow_one] at hlt
  obtain ⟨a, hap, hap2⟩ := SetLike.exists_of_lt hlt
  -- `a` is not a square in `K`
  have hnsq : ∀ c : K, c ^ 2 ≠ (a : K) := by
    intro c hc
    have hci : IsIntegral ℤ c :=
      IsIntegral.of_pow (n := 2) (by norm_num) (by rw [hc]; exact RingOfIntegers.isIntegral_coe a)
    obtain ⟨c', hc'⟩ : ∃ c' : 𝓞 K, algebraMap (𝓞 K) K c' = c :=
      ⟨_, RingOfIntegers.map_mk c (show c ∈ integralClosure ℤ K from hci)⟩
    have hc2 : c' ^ 2 = a := by
      apply RingOfIntegers.ext
      show algebraMap (𝓞 K) K (c' ^ 2) = algebraMap (𝓞 K) K a
      rw [map_pow, hc']
      exact hc
    have hcp : c' ∈ p := hp.mem_of_pow_mem 2 (by rw [hc2]; exact hap)
    apply hap2
    rw [← hc2]
    exact Ideal.pow_mem_pow hcp 2
  have hirr : Irreducible (X ^ 2 - C (a : K)) :=
    (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).mpr hnsq
  have hfact : Fact (Irreducible (X ^ 2 - C (a : K))) := ⟨hirr⟩
  have hfin : Module.Finite K (AdjoinRoot (X ^ 2 - C (a : K))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hnf : NumberField (AdjoinRoot (X ^ 2 - C (a : K))) := NumberField.of_module_finite K _
  refine ⟨AdjoinRoot (X ^ 2 - C (a : K)), inferInstance, hnf, inferInstance, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_pow_sub_C]
  · -- the square root of `a`
    have hb : (AdjoinRoot.root (X ^ 2 - C (a : K))) ^ 2
        = algebraMap K (AdjoinRoot (X ^ 2 - C (a : K))) (a : K) := by
      have h := AdjoinRoot.eval₂_root (X ^ 2 - C (a : K))
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
      exact h
    have hbi : IsIntegral ℤ (AdjoinRoot.root (X ^ 2 - C (a : K))) := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hb]
      exact (RingOfIntegers.isIntegral_coe a).algebraMap
    obtain ⟨β, hβ0⟩ : ∃ β : 𝓞 (AdjoinRoot (X ^ 2 - C (a : K))),
        algebraMap (𝓞 (AdjoinRoot (X ^ 2 - C (a : K)))) (AdjoinRoot (X ^ 2 - C (a : K))) β
          = AdjoinRoot.root (X ^ 2 - C (a : K)) :=
      ⟨_, RingOfIntegers.map_mk _
        (show AdjoinRoot.root (X ^ 2 - C (a : K)) ∈ integralClosure ℤ _ from hbi)⟩
    have hβ : β ^ 2 = algebraMap (𝓞 K) (𝓞 (AdjoinRoot (X ^ 2 - C (a : K)))) a := by
      apply RingOfIntegers.ext
      show algebraMap (𝓞 (AdjoinRoot (X ^ 2 - C (a : K)))) (AdjoinRoot (X ^ 2 - C (a : K))) (β ^ 2)
        = algebraMap K (AdjoinRoot (X ^ 2 - C (a : K))) (algebraMap (𝓞 K) K a)
      rw [map_pow, hβ0]
      exact hb
    obtain ⟨P, -, hPprime, hPover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p
      (⊥ : Ideal (𝓞 (AdjoinRoot (X ^ 2 - C (a : K))))) (by
        intro x hx
        have h0 : algebraMap (𝓞 K) (𝓞 (AdjoinRoot (X ^ 2 - C (a : K)))) x = 0 := hx
        have h1 : x = 0 := by
          apply RingOfIntegers.ext
          have h2 := congrArg (fun y : 𝓞 (AdjoinRoot (X ^ 2 - C (a : K))) =>
            (y : AdjoinRoot (X ^ 2 - C (a : K)))) h0
          have h3 : algebraMap K (AdjoinRoot (X ^ 2 - C (a : K))) (x : K) = 0 := h2
          show algebraMap (𝓞 K) K x = algebraMap (𝓞 K) K 0
          rw [map_zero]
          exact (map_eq_zero _).mp h3
        rw [h1]
        exact zero_mem p)
    exact ⟨P, hPprime, hPover, ram K _ p hp0 a hap hap2 β hβ P hPover⟩
