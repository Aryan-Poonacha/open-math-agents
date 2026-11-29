import OMAStatements.S_mo_361651

namespace OMA.P_mo_361651

open MeasureTheory Set OMA.S_mo_361651
open scoped ENNReal

theorem mass_in (n : ℕ) (hn : 0 < n) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1 / (n : ℝ)) :
    unif n (Ioo a b) = ENNReal.ofReal ((n : ℝ) * (b - a)) := by
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  rw [unif, ProbabilityTheory.cond_apply measurableSet_Ioo,
    Set.inter_eq_right.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div, inv_inv]

theorem mass_out (n : ℕ) (a b : ℝ) (ha : 1 / (n : ℝ) ≤ a) : unif n (Ioo a b) = 0 := by
  have hempty : Ioo (0 : ℝ) (1 / (n : ℝ)) ∩ Ioo a b = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, h2, _⟩
    linarith
  rw [unif, ProbabilityTheory.cond_apply measurableSet_Ioo, hempty]
  simp

theorem far (n : ℕ) (hn : 5 ≤ n) : 1 / (n : ℝ) ≤ 5 / 24 := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) h5
  linarith

theorem pair_bound (n : ℕ) (a b : ℝ) (h1 : 8 / 24 ≤ a) (h2 : b ≤ 12 / 24) (h3 : b - a = 2 / 24) :
    (unif n (Ioo (5 / 24) (6 / 24)) + unif n (Ioo a b) ≤ ENNReal.ofReal (6 / 24)) ∧
    (Odd n → unif n (Ioo (5 / 24) (6 / 24)) + unif n (Ioo a b) ≤ ENNReal.ofReal (3 / 24)) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · rw [mass_out 0 _ _ (by norm_num), mass_out 0 _ _ (by norm_num; linarith)]
      simp
    · rw [mass_in 1 (by norm_num) _ _ (by norm_num) (by norm_num),
        mass_in 1 (by norm_num) _ _ (by linarith) (by norm_num; linarith),
        ← ENNReal.ofReal_add (by norm_num) (by rw [h3]; norm_num)]
      exact ⟨ENNReal.ofReal_le_ofReal (by rw [h3]; norm_num),
        fun _ => ENNReal.ofReal_le_ofReal (by rw [h3]; norm_num)⟩
    · rw [mass_in 2 (by norm_num) _ _ (by norm_num) (by norm_num),
        mass_in 2 (by norm_num) _ _ (by linarith) (by norm_num; linarith),
        ← ENNReal.ofReal_add (by norm_num) (by rw [h3]; norm_num)]
      exact ⟨ENNReal.ofReal_le_ofReal (by rw [h3]; norm_num),
        fun ho => absurd ho (by decide)⟩
    · rw [mass_in 3 (by norm_num) _ _ (by norm_num) (by norm_num),
        mass_out 3 _ _ (by norm_num; linarith), add_zero]
      exact ⟨ENNReal.ofReal_le_ofReal (by norm_num),
        fun _ => ENNReal.ofReal_le_ofReal (by norm_num)⟩
    · rw [mass_in 4 (by norm_num) _ _ (by norm_num) (by norm_num),
        mass_out 4 _ _ (by norm_num; linarith), add_zero]
      exact ⟨ENNReal.ofReal_le_ofReal (by norm_num),
        fun ho => absurd ho (by decide)⟩
  · rw [mass_out n _ _ (far n h), mass_out n _ _ ((far n h).trans (by linarith))]
    simp

theorem fails (N : Set ℕ) (c d : ℕ) (hc : c ∈ N) (hd : d ∈ N) (u p q : ℝ)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hq : 0 ≤ q) (hlt : u + u < p + q)
    (hU : ∀ n ∈ N, ∀ a b : ℝ, 8 / 24 ≤ a → b ≤ 12 / 24 → b - a = 2 / 24 →
      unif n (Ioo (5 / 24) (6 / 24)) + unif n (Ioo a b) ≤ ENNReal.ofReal u)
    (hP : ENNReal.ofReal p ≤ unif c (Ioo (5 / 24) (6 / 24)) +
      (unif c (Ioo (8 / 24) (10 / 24)) + unif c (Ioo (10 / 24) (12 / 24))))
    (hQ : ENNReal.ofReal q ≤ unif d (Ioo (5 / 24) (6 / 24))) :
    FailsCondition5 N := by
  have hIX : Disjoint (Ioo (5 / 24 : ℝ) (6 / 24)) (Ioo (8 / 24 : ℝ) (10 / 24) ∪
      Ioo (10 / 24 : ℝ) (12 / 24)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ (⟨h2, _⟩ | ⟨h2, _⟩) <;> linarith
  have hXY : Disjoint (Ioo (8 / 24 : ℝ) (10 / 24)) (Ioo (10 / 24 : ℝ) (12 / 24)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨h2, _⟩
    linarith
  refine ⟨Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24),
    Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24),
    measurableSet_Ioo.union measurableSet_Ioo, measurableSet_Ioo.union measurableSet_Ioo, ?_, ?_, ?_⟩
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hA : upper N (Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) ≤ ENNReal.ofReal u :=
    iSup₂_le fun n hn => (measure_union_le _ _).trans
      (hU n hn _ _ (by norm_num) (by norm_num) (by norm_num))
  have hB : upper N (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24)) ≤ ENNReal.ofReal u :=
    iSup₂_le fun n hn => (measure_union_le _ _).trans
      (hU n hn _ _ (by norm_num) (by norm_num) (by norm_num))
  have hsub : Ioo (5 / 24 : ℝ) (6 / 24) ∪ (Ioo (8 / 24 : ℝ) (10 / 24) ∪
      Ioo (10 / 24 : ℝ) (12 / 24)) ⊆ (Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) ∪
      (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24)) := by
    rintro x (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hsub' : Ioo (5 / 24 : ℝ) (6 / 24) ⊆ (Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) ∩
      (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24)) := fun x h => ⟨Or.inl h, Or.inl h⟩
  have hPc : ENNReal.ofReal p ≤ upper N ((Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) ∪
      (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24))) := by
    have e : unif c (Ioo (5 / 24 : ℝ) (6 / 24) ∪ (Ioo (8 / 24 : ℝ) (10 / 24) ∪
        Ioo (10 / 24 : ℝ) (12 / 24))) = unif c (Ioo (5 / 24) (6 / 24)) +
        (unif c (Ioo (8 / 24) (10 / 24)) + unif c (Ioo (10 / 24) (12 / 24))) := by
      rw [measure_union hIX (measurableSet_Ioo.union measurableSet_Ioo),
        measure_union hXY measurableSet_Ioo]
    refine (hP.trans (e ▸ measure_mono hsub)).trans ?_
    exact le_iSup₂ (f := fun n (_ : n ∈ N) => unif n ((Ioo (5 / 24) (6 / 24) ∪
      Ioo (8 / 24) (10 / 24)) ∪ (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24)))) c hc
  have hQd : ENNReal.ofReal q ≤ upper N ((Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) ∩
      (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24))) := by
    refine (hQ.trans (measure_mono hsub')).trans ?_
    exact le_iSup₂ (f := fun n (_ : n ∈ N) => unif n ((Ioo (5 / 24) (6 / 24) ∪
      Ioo (8 / 24) (10 / 24)) ∩ (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24)))) d hd
  calc upper N (Ioo (5 / 24) (6 / 24) ∪ Ioo (8 / 24) (10 / 24)) +
        upper N (Ioo (5 / 24) (6 / 24) ∪ Ioo (10 / 24) (12 / 24))
      ≤ ENNReal.ofReal u + ENNReal.ofReal u := add_le_add hA hB
    _ = ENNReal.ofReal (u + u) := (ENNReal.ofReal_add hu hu).symm
    _ < ENNReal.ofReal (p + q) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
    _ = ENNReal.ofReal p + ENNReal.ofReal q := ENNReal.ofReal_add hp hq
    _ ≤ _ := add_le_add hPc hQd

theorem lo1 : ENNReal.ofReal (5 / 24) ≤ unif 1 (Ioo (5 / 24) (6 / 24)) +
    (unif 1 (Ioo (8 / 24) (10 / 24)) + unif 1 (Ioo (10 / 24) (12 / 24))) := by
  rw [mass_in 1 (by norm_num) _ _ (by norm_num) (by norm_num),
    mass_in 1 (by norm_num) _ _ (by norm_num) (by norm_num),
    mass_in 1 (by norm_num) _ _ (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem lo2 : ENNReal.ofReal (10 / 24) ≤ unif 2 (Ioo (5 / 24) (6 / 24)) +
    (unif 2 (Ioo (8 / 24) (10 / 24)) + unif 2 (Ioo (10 / 24) (12 / 24))) := by
  rw [mass_in 2 (by norm_num) _ _ (by norm_num) (by norm_num),
    mass_in 2 (by norm_num) _ _ (by norm_num) (by norm_num),
    mass_in 2 (by norm_num) _ _ (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem lo3 : ENNReal.ofReal (3 / 24) ≤ unif 3 (Ioo (5 / 24) (6 / 24)) := by
  rw [mass_in 3 (by norm_num) _ _ (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem lo4 : ENNReal.ofReal (4 / 24) ≤ unif 4 (Ioo (5 / 24) (6 / 24)) := by
  rw [mass_in 4 (by norm_num) _ _ (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem oddCase (N : Set ℕ) (hN : ∀ n ∈ N, Odd n) (h1 : 1 ∈ N) (h3 : 3 ∈ N) :
    FailsCondition5 N :=
  fails N 1 3 h1 h3 (3 / 24) (5 / 24) (3 / 24) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun n hn a b ha hb hab => (pair_bound n a b ha hb hab).2 (hN n hn)) lo1 lo3

theorem evenCase (N : Set ℕ) (h2 : 2 ∈ N) (h4 : 4 ∈ N) : FailsCondition5 N :=
  fails N 2 4 h2 h4 (6 / 24) (10 / 24) (4 / 24) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun n _ a b ha hb hab => (pair_bound n a b ha hb hab).1) lo2 lo4

end OMA.P_mo_361651

theorem OMA.solution : type_of% @OMA.S_mo_361651.main := by
  refine ⟨OMA.P_mo_361651.oddCase _ (fun n hn => hn) (by decide) (by decide),
    OMA.P_mo_361651.evenCase _ ⟨by norm_num, by decide⟩ ⟨by norm_num, by decide⟩,
    OMA.P_mo_361651.evenCase _ (by norm_num) (by norm_num)⟩
