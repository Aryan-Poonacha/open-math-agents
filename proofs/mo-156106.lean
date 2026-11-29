import OMAStatements.S_mo_156106

open Finset

namespace OMA.P_mo_156106

open OMA.S_mo_156106

/-- Monotone `r`-tuples with entries at most `n`. -/
def M (r n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (n + 1)).filter
    (fun f => ∀ i j : Fin r, i ≤ j → f i ≤ f j)

theorem mem_M {r n : ℕ} {f : Fin r → ℕ} :
    f ∈ M r n ↔ (∀ i, f i ≤ n) ∧ ∀ i j : Fin r, i ≤ j → f i ≤ f j := by
  simp [M, Fintype.mem_piFinset]

theorem p_eq (w n r : ℕ) : p w n r = ((M r n).filter fun f => ∑ i, f i = w).card := by
  unfold p M
  rw [Finset.filter_filter]

theorem sum_p (n r : ℕ) : ∑ w ∈ range (r * n + 1), p w n r = (M r n).card := by
  simp only [p_eq]
  refine (Finset.card_eq_sum_card_fiberwise (f := fun f : Fin r → ℕ => ∑ i, f i) ?_).symm
  intro f hf
  have h := Finset.sum_le_card_nsmul (univ : Finset (Fin r)) f n
    (fun i _ => (mem_M.mp hf).1 i)
  simp only [card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact mem_range.mpr (Nat.lt_succ_of_le h)

theorem p_pos (n s : ℕ) : 0 < p (n * s) n (2 * s) := by
  rw [p_eq]
  refine Finset.card_pos.mpr ⟨fun i => if i.val < s then 0 else n, mem_filter.mpr ⟨?_, ?_⟩⟩
  · refine mem_M.mpr ⟨fun i => ?_, fun i j hij => ?_⟩
    · show (if i.val < s then 0 else n) ≤ n
      split_ifs <;> omega
    · have h : i.val ≤ j.val := hij
      show (if i.val < s then 0 else n) ≤ (if j.val < s then 0 else n)
      split_ifs <;> omega
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < s then 0 else n) (2 * s), two_mul,
      Finset.sum_range_add]
    have h1 : ∑ x ∈ range s, (if x < s then 0 else n) = 0 :=
      Finset.sum_eq_zero fun x hx => if_pos (mem_range.mp hx)
    have h2 : ∑ x ∈ range s, (if s + x < s then 0 else n) = s * n := by
      rw [Finset.sum_congr rfl fun x _ => if_neg (by omega : ¬ s + x < s), Finset.sum_const,
        card_range, smul_eq_mul]
    rw [h1, h2, zero_add, mul_comm]

theorem p_le (w n m : ℕ) : p w n (m + 1) ≤ (M m n).card := by
  rw [p_eq]
  refine Finset.card_le_card_of_injOn (fun f i => f (Fin.castSucc i)) ?_ ?_
  · intro f hf
    have h := mem_M.mp (mem_filter.mp (Finset.mem_coe.mp hf)).1
    exact Finset.mem_coe.mpr (mem_M.mpr ⟨fun i => h.1 _, fun i j hij =>
      h.2 _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)⟩)
  · intro f hf f' hf' heq
    have h1 := (mem_filter.mp (Finset.mem_coe.mp hf)).2
    have h2 := (mem_filter.mp (Finset.mem_coe.mp hf')).2
    rw [Fin.sum_univ_castSucc] at h1 h2
    have h3 : ∑ i : Fin m, f (Fin.castSucc i) = ∑ i : Fin m, f' (Fin.castSucc i) :=
      congrArg (fun g : Fin m → ℕ => ∑ i, g i) heq
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact congrFun heq i'
    · omega

theorem half (m n : ℕ) : (M m n).card ≤ 2 ^ m * (M m (n / 2)).card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun g i => g i / 2) ?_ (2 ^ m) ?_
  · intro g hg
    have h := mem_M.mp hg
    exact mem_M.mpr ⟨fun i => Nat.div_le_div_right (h.1 i),
      fun i j hij => Nat.div_le_div_right (h.2 i j hij)⟩
  · intro b _
    have h1 : ((M m n).filter fun g => (fun i => g i / 2) = b).card
        ≤ (Fintype.piFinset fun _ : Fin m => Finset.range 2).card := by
      refine Finset.card_le_card_of_injOn (fun g i => g i % 2) ?_ ?_
      · intro g _
        exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
          mem_range.mpr (Nat.mod_lt _ (by norm_num)))
      · intro g hg g' hg' heq
        have e1 := (mem_filter.mp (Finset.mem_coe.mp hg)).2
        have e2 := (mem_filter.mp (Finset.mem_coe.mp hg')).2
        funext i
        have a1 := congrFun e1 i
        have a2 := congrFun e2 i
        have a3 := congrFun heq i
        dsimp only at a1 a2 a3
        omega
    rw [Fintype.card_piFinset] at h1
    simpa using h1

theorem app (m n : ℕ) : (M m (n / 2)).card * (n + 1 - n / 2) ≤ (M (m + 1) n).card := by
  have h : ((M m (n / 2)) ×ˢ Finset.Icc (n / 2) n).card ≤ (M (m + 1) n).card := by
    refine Finset.card_le_card_of_injOn
      (fun q : (Fin m → ℕ) × ℕ => (Fin.snoc q.1 q.2 : Fin (m + 1) → ℕ)) ?_ ?_
    · rintro ⟨g, j⟩ hq
      have hq' := Finset.mem_product.mp (Finset.mem_coe.mp hq)
      have hg := mem_M.mp hq'.1
      have hj := Finset.mem_Icc.mp hq'.2
      refine Finset.mem_coe.mpr (mem_M.mpr ⟨fun i => ?_, fun a b hab => ?_⟩)
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · show (Fin.snoc g j : Fin (m + 1) → ℕ) (Fin.castSucc i') ≤ n
          rw [Fin.snoc_castSucc]
          exact (hg.1 i').trans (Nat.div_le_self n 2)
        · show (Fin.snoc g j : Fin (m + 1) → ℕ) (Fin.last m) ≤ n
          rw [Fin.snoc_last]
          exact hj.2
      · show (Fin.snoc g j : Fin (m + 1) → ℕ) a ≤ (Fin.snoc g j : Fin (m + 1) → ℕ) b
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hg.2 a' b' (Fin.castSucc_le_castSucc_iff.mp hab)
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact (hg.1 a').trans hj.1
        · exact absurd hab (not_le.mpr (Fin.castSucc_lt_last b'))
        · exact le_rfl
    · rintro ⟨g, j⟩ _ ⟨g', j'⟩ _ heq
      have h1 := congrArg (fun f : Fin (m + 1) → ℕ => Fin.init f) heq
      have h2 := congrFun heq (Fin.last m)
      simp only [Fin.init_snoc] at h1
      simp only [Fin.snoc_last] at h2
      exact Prod.ext h1 h2
  rwa [Finset.card_product, Nat.card_Icc] at h

end OMA.P_mo_156106

open OMA.P_mo_156106 OMA.S_mo_156106 in
theorem OMA.solution : type_of% @OMA.S_mo_156106.main := by
  intro s hs
  obtain ⟨m, hm⟩ : ∃ m, 2 * s = m + 1 := ⟨2 * s - 1, by omega⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 2 ^ (m + 1)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  refine Filter.tendsto_atTop_mono (fun n => ?_) hlim
  have hpos := p_pos n s
  have hple := p_le (n * s) n m
  rw [hm] at hpos
  have hnum : ∑ w ∈ Finset.range (2 * n * s + 1), (p w n (2 * s) : ℝ)
      = ((M (m + 1) n).card : ℝ) := by
    have h := sum_p n (2 * s)
    rw [show 2 * s * n = 2 * n * s by ring] at h
    rw [← Nat.cast_sum, h, hm]
  have hk : n * p (n * s) n (m + 1) ≤ 2 ^ (m + 1) * (M (m + 1) n).card := by
    have h1 := half m n
    have h2 := app m n
    have h3 : n ≤ 2 * (n + 1 - n / 2) := by omega
    calc n * p (n * s) n (m + 1) ≤ (2 * (n + 1 - n / 2)) * (M m n).card :=
          Nat.mul_le_mul h3 hple
      _ ≤ (2 * (n + 1 - n / 2)) * (2 ^ m * (M m (n / 2)).card) :=
          Nat.mul_le_mul_left _ h1
      _ = 2 * 2 ^ m * ((M m (n / 2)).card * (n + 1 - n / 2)) := by ring
      _ ≤ 2 * 2 ^ m * (M (m + 1) n).card := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (m + 1) * (M (m + 1) n).card := by ring
  rw [hnum, hm]
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hpos)]
  have hk' : ((n * p (n * s) n (m + 1) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) * (M (m + 1) n).card : ℕ) : ℝ) := by
    exact_mod_cast hk
  push_cast at hk'
  linarith
