import OMAStatements.S_oeis_a400884

open OMA.S_oeis_a400884

-- A linear remainder bounds each jump by a constant times the side length.
private theorem jumpBound {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, N ≤ n → |(a n : ℝ) - (K * (n:ℝ)^2 - L * n * Real.log n)| ≤ C * n)
    (n : ℕ) (hn : N ≤ n) (hn' : 1 ≤ n) :
    (a (n+1) : ℝ) - a n ≤ (2*C+2*K) * (n+1) := by
  have hk : 0 ≤ K := tsum_nonneg fun _ => sq_nonneg _
  have hl : 0 ≤ L := by
    unfold L
    have : 0 ≤ Real.log (1 + Real.sqrt 2) := Real.log_nonneg (by linarith [Real.sqrt_nonneg 2])
    positivity
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hlog := Real.log_nonneg hnr
  have hlog' : Real.log (n:ℝ) ≤ Real.log ((n:ℝ)+1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmono : L * n * Real.log n ≤ L * ((n:ℝ)+1) * Real.log ((n:ℝ)+1) := by
    gcongr
    linarith
  have h₁ := (abs_le.mp (h n hn)).1
  have h₂ := (abs_le.mp (h (n+1) (by omega))).2
  push_cast at h₂
  nlinarith

private theorem leg_pos (s : Shape) : 0 < s.val.2 := s.property.1.trans s.property.2.1

private theorem memShapes (s : Shape) (n : ℕ) : s ∈ shapes n ↔ s.val.2 ≤ n := by
  have h := s.property.2.1
  simp [shapes]
  omega

private theorem count_mono (n : ℕ) (s : Shape) : count n s ≤ count (n+1) s := by
  unfold count
  gcongr <;> omega

private theorem jumpTerm (n : ℕ) (s : Shape) (hd : s.val.2 ∣ n+1) :
    (n+1) / s.val.2 + count n s ≤ count (n+1) s := by
  have h₁ := Nat.succ_div_of_dvd hd
  have h₂ : n / hyp s.val ≤ (n+1) / hyp s.val := Nat.div_le_div_right (by omega)
  unfold count
  rw [h₁]
  calc
    _ ≤ (n / s.val.2 + 1 + n / hyp s.val)^2 := by ring_nf; omega
    _ ≤ _ := by gcongr

private theorem jumpLower (S : Finset Shape) (n : ℕ)
    (hd : ∀ s ∈ S, s.val.2 ∣ n+1) :
    ((n+1:ℕ):ℝ) * (∑ s ∈ S, 1 / (s.val.2 : ℝ)) ≤ (a (n+1) : ℝ) - a n := by
  classical
  have hsub : S ⊆ shapes (n+1) := by
    intro s hs
    exact (memShapes _ _).2 (Nat.le_of_dvd (by omega) (hd s hs))
  have hprev : shapes n ⊆ shapes (n+1) := by
    intro s hs
    exact (memShapes _ _).2 ((memShapes _ _).1 hs |>.trans (by omega))
  have conv (m : ℕ) : (a m : ℝ) = ∑ s ∈ shapes m, (count m s : ℝ) := by
    simp [a]
  rw [conv,conv,Finset.mul_sum]
  calc
    _ ≤ ∑ s ∈ S, ((count (n+1) s : ℝ) - count n s) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [mul_one_div, ← Nat.cast_div (hd s hs) (by exact_mod_cast (leg_pos s).ne')]
      have ht := jumpTerm n s (hd s hs)
      exact le_sub_iff_add_le.mpr (by exact_mod_cast ht)
    _ ≤ ∑ s ∈ shapes (n+1), ((count (n+1) s : ℝ) - count n s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => sub_nonneg.mpr (by exact_mod_cast count_mono n s)
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib]
      apply sub_le_sub_left
      exact Finset.sum_le_sum_of_subset_of_nonneg hprev fun _ _ _ => Nat.cast_nonneg _

-- At a common multiple, the jumps from all the selected longer legs add.
private theorem sumLegs {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, N ≤ n → |(a n : ℝ) - (K * (n:ℝ)^2 - L * n * Real.log n)| ≤ C * n) :
    Summable (fun s : Shape => 1 / (s.val.2 : ℝ)) := by
  apply summable_of_sum_le (c := 2*C+2*K) (fun _ => by positivity)
  intro S
  let P := ∏ s ∈ S, s.val.2
  have hP : 0 < P := Finset.prod_pos fun s _ => leg_pos s
  let n := (N+2)*P - 1
  have hsize : N+2 ≤ (N+2)*P := Nat.le_mul_of_pos_right _ hP
  have he : n+1 = (N+2)*P := by dsimp [n]; omega
  have hd (s) (hs : s ∈ S) : s.val.2 ∣ n+1 := by
    rw [he]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hs) _
  have hj := (jumpLower S n hd).trans (jumpBound hC h n (by omega) (by omega))
  push_cast at hj
  rw [mul_comm (2*C+2*K)] at hj
  exact (le_of_mul_le_mul_left hj (by positivity))

-- For each prime p at least 16, take q = 2, 4, ..., 2 floor(p/8).
private abbrev BigPrime := ↥({p : Nat.Primes | p.val < 16}ᶜ : Set Nat.Primes)
private abbrev Idx := (p : BigPrime) × Fin (p.val.val / 8)

private def parP (i : Idx) : ℕ := i.1.val.val
private def parQ (i : Idx) : ℕ := 2 * (i.2.val + 1)
private def legs (i : Idx) : ℕ × ℕ :=
  (2 * parP i * parQ i, parP i ^ 2 - parQ i ^ 2)

private theorem parBounds (i : Idx) : 0 < parQ i ∧ 4 * parQ i ≤ parP i := by
  have h := i.2.isLt
  change i.2.val < parP i / 8 at h
  unfold parQ
  omega

private theorem diffEq (i : Idx) : (legs i).2 + parQ i ^2 = parP i ^2 := by
  apply Nat.sub_add_cancel
  have h := (parBounds i).2
  gcongr
  omega

private theorem hypLegs (i : Idx) : hyp (legs i) = parP i^2 + parQ i^2 := by
  have hd := diffEq i
  have hw : (legs i).1^2 + (legs i).2^2 = (parP i^2 + parQ i^2)^2 := by
    change (2 * parP i * parQ i)^2 + (legs i).2^2 = _
    calc
      _ = 4 * parP i^2 * parQ i^2 + (legs i).2^2 := by ring
      _ = _ := by rw [← hd]; ring
  exact (congrArg Nat.sqrt hw).trans (Nat.sqrt_eq' _)

private theorem primLegs (i : Idx) : primitive (legs i) := by
  have ⟨hq, hq4⟩ := parBounds i
  have hq₁ : parQ i < parP i := by omega
  have hp : (parP i).Prime := i.1.val.property
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hco := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hq₁)
  have hd := diffEq i
  have hleg : (legs i).1 < (legs i).2 := by
    change 2 * parP i * parQ i < _
    nlinarith [Nat.mul_le_mul_right (parP i) hq4,
      Nat.mul_le_mul_right (parQ i) hq4, Nat.mul_pos hq hq]
  have hpy : (PythagoreanTriple ((legs i).1 : ℤ) ((legs i).2 : ℤ)
      ((parP i^2 + parQ i^2 : ℕ) : ℤ)) ∧ Int.gcd ((legs i).1 : ℤ) ((legs i).2 : ℤ) = 1 := by
    apply PythagoreanTriple.coprime_classification.mpr
    refine ⟨parP i, parQ i, Or.inr ⟨by simp [legs], ?_⟩, Or.inl (by push_cast; rfl), ?_, Or.inr ⟨?_,?_⟩⟩
    · apply eq_sub_of_add_eq
      exact_mod_cast hd
    · exact hco
    · exact_mod_cast hodd
    · simp [parQ]
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq, hleg, hpy.2, ?_⟩
  rw [hypLegs]
  have eqn := hpy.1.eq
  simp only [← sq] at eqn
  exact_mod_cast eqn

private def asShape (i : Idx) : Shape := ⟨legs i, primLegs i⟩

private theorem asShape_inj : Function.Injective asShape := by
  intro i j hij
  have he := congrArg Subtype.val hij
  change legs i = legs j at he
  have hz : parP i^2 + parQ i^2 = parP j^2 + parQ j^2 := by
    simpa only [hypLegs] using congrArg hyp he
  have hd := congrArg Prod.snd he
  have hpi : parP i = parP j := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change parP i^2 = parP j^2
    have di := diffEq i
    have dj := diffEq j
    omega
  have hqi : parQ i = parQ j := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change parQ i^2 = parQ j^2
    rw [hpi] at hz
    omega
  rcases i with ⟨⟨⟨p,hp⟩,hlarge⟩,i⟩
  rcases j with ⟨⟨⟨q,hq⟩,hlarge'⟩,j⟩
  change p = q at hpi
  subst q
  congr 1
  apply Fin.ext
  change 2*(i.val+1) = 2*(j.val+1) at hqi
  omega

-- These distinct triples contribute at least 1/(16p) for each p.
private theorem divergeLegs : ¬ Summable (fun s : Shape => 1 / (s.val.2 : ℝ)) := by
  intro h
  have hcomp := h.comp_injective asShape_inj
  let F (i : Idx) : ℝ := 1 / ((asShape i).val.2 : ℝ)
  have hsum : Summable (fun p : BigPrime => ∑' j : Fin (p.val.val / 8), F ⟨p,j⟩) :=
    ((summable_sigma_of_nonneg (f := F) (fun _ => by dsimp [F]; positivity)).mp hcomp).2
  have htail : Summable (fun p : BigPrime => 1 / (p.val.val : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hsum.mul_left 16)
    intro p
    rw [tsum_fintype]
    have hp : 16 ≤ p.val.val := by have := p.property; change ¬ p.val.val < 16 at this; omega
    have hpr : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
    have hfloor : (p.val.val : ℝ) ≤ 16 * ((p.val.val / 8 : ℕ) : ℝ) := by
      exact_mod_cast (show p.val.val ≤ 16 * (p.val.val / 8) by omega)
    calc
      1 / (p.val.val : ℝ) ≤ 16 * (∑ _j : Fin (p.val.val / 8), 1 / (p.val.val : ℝ)^2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        nlinarith
      _ ≤ _ := by
        gcongr with j
        dsimp [F]
        apply one_div_le_one_div_of_le (by exact_mod_cast leg_pos (asShape ⟨p,j⟩))
        exact_mod_cast (Nat.sub_le (p.val.val^2) (parQ ⟨p,j⟩^2))
  have hfinite : {p : Nat.Primes | p.val < 16}.Finite :=
    (Set.finite_lt_nat 16).preimage Subtype.val_injective.injOn
  exact Nat.Primes.not_summable_one_div (hfinite.summable_compl_iff.mp htail)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400884.main) := by
  rintro ⟨C,hC,N,h⟩
  exact divergeLegs (sumLegs hC h)
