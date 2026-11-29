import OMAStatements.S_mo_448683

open Finset OMA.S_mo_448683

namespace OMA.S_mo_448683.Proof

-- For every pair, its left endpoint determines its right endpoint throughout F.
theorem matching_bound (m k : ℕ) (l r : ℕ → ℕ) (U : Finset ℕ) (F : Finset (Finset ℕ))
    (size : U.card = 2*(m+k)) (t : ℕ) (ht : ∀ A ∈ F, A ⊆ U ∧ A.card = t)
    (ends : ∀ i < k, l i ∈ U ∧ r i ∈ U)
    (li : ∀ i < k, ∀ j < k, l i = l j → i=j)
    (ri : ∀ i < k, ∀ j < k, r i = r j → i=j)
    (disj : ∀ i < k, ∀ j < k, l i ≠ r j)
    (dep : ∀ i < k, ∀ A ∈ F, ∀ B ∈ F, (l i ∈ A ↔ l i ∈ B) → (r i ∈ A ↔ r i ∈ B)) :
    F.card ≤ 2^k * Nat.centralBinom m := by
  classical
  induction k generalizing U F t with
  | zero =>
    have sub : F ⊆ U.powersetCard t := fun A hA ↦ mem_powersetCard.mpr (ht A hA)
    have h := card_le_card sub
    simp only [card_powersetCard,size,Nat.add_zero] at h
    simpa using h.trans (Nat.choose_le_centralBinom ..)
  | succ k ih =>
    let D : Finset ℕ := {l k, r k}
    have hk : k < k+1 := by omega
    have hne := disj k hk k hk
    have dsub : D ⊆ U := by
      intro x hx
      rcases (show x = l k ∨ x = r k by simpa [D] using hx) with rfl|rfl
      · exact (ends k hk).1
      · exact (ends k hk).2
    have sz : (U \ D).card = 2*(m+k) := by
      rw [card_sdiff_of_subset dsub,size]
      have hd : D.card = 2 := by simp [D,hne]
      omega
    have avoid (i : ℕ) (hi : i < k) : l i ∉ D ∧ r i ∉ D := by
      have h1 : l i ≠ l k := fun e ↦ hi.ne (li i (by omega) k hk e)
      have h2 : r i ≠ r k := fun e ↦ hi.ne (ri i (by omega) k hk e)
      simp [D,h1,h2,disj i (by omega) k hk,Ne.symm (disj k hk i (by omega))]
    have newends (i : ℕ) (hi : i < k) : l i ∈ U \ D ∧ r i ∈ U \ D :=
      ⟨mem_sdiff.mpr ⟨(ends i (by omega)).1,(avoid i hi).1⟩,
       mem_sdiff.mpr ⟨(ends i (by omega)).2,(avoid i hi).2⟩⟩
    have bound (G : Finset (Finset ℕ)) (hG : G ⊆ F)
        (fix : ∀ A ∈ G, ∀ B ∈ G, (l k ∈ A ↔ l k ∈ B)) :
        G.card ≤ 2^k * Nat.centralBinom m := by
      rcases G.eq_empty_or_nonempty with rfl|⟨B,hB⟩
      · simp
      let eraseD := fun A : Finset ℕ ↦ A \ D
      have inter_eq (A : Finset ℕ) (hA : A ∈ G) : A ∩ D = B ∩ D := by
        have hL := fix A hA B hB
        have hR := dep k hk A (hG hA) B (hG hB) hL
        ext x
        by_cases hx : x ∈ D
        · rcases (show x = l k ∨ x = r k by simpa [D] using hx) with rfl|rfl <;> simp [hx,hL,hR]
        · simp [hx]
      have inj : (G : Set (Finset ℕ)).InjOn eraseD := by
        intro A hA A' hA' hh
        calc A = (A \ D) ∪ (A ∩ D) := (sdiff_union_inter A D).symm
             _ = (A' \ D) ∪ (A' ∩ D) := by rw [show A \ D = A' \ D from hh,inter_eq _ hA,inter_eq _ hA']
             _ = A' := sdiff_union_inter A' D
      rw [← card_image_of_injOn inj]
      refine ih _ _ sz (eraseD B).card ?_ newends
        (fun i hi j hj ↦ li i (by omega) j (by omega))
        (fun i hi j hj ↦ ri i (by omega) j (by omega))
        (fun i hi j hj ↦ disj i (by omega) j (by omega)) ?_
      · rintro _ h
        obtain ⟨A,hA,rfl⟩ := mem_image.mp h
        refine ⟨sdiff_subset_sdiff_left D (ht A (hG hA)).1,?_⟩
        have h1 := card_sdiff_add_card_inter A D
        have h2 := card_sdiff_add_card_inter B D
        rw [inter_eq _ hA,(ht A (hG hA)).2] at h1
        rw [(ht B (hG hB)).2] at h2
        unfold eraseD
        omega
      · intro i hi A hA A' hA' hl
        obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
        obtain ⟨Y,hY,rfl⟩ := mem_image.mp hA'
        simpa [eraseD,(avoid i hi).2] using dep i (by omega) X (hG hX) Y (hG hY)
          (by simpa [eraseD,(avoid i hi).1] using hl)
    have h1 := bound (F.filter (l k ∈ ·)) (filter_subset _ _) (by
      intro A hA B hB; exact iff_of_true (mem_filter.mp hA).2 (mem_filter.mp hB).2)
    have h2 := bound (F.filter (l k ∉ ·)) (filter_subset _ _) (by
      intro A hA B hB; exact iff_of_false (mem_filter.mp hA).2 (mem_filter.mp hB).2)
    have both := card_filter_add_card_filter_not (s := F) (fun A ↦ l k ∈ A)
    rw [pow_succ, Nat.mul_right_comm,← both]
    omega

def oneMode (U : Finset ℕ) (n s : ℕ) (same : Bool) : Finset (Finset ℕ) :=
  if same then (U.powersetCard n).filter (fun A ↦ s ∉ image₂ Nat.add A (U \ A))
  else (U.powersetCard n).filter (fun A ↦ s ∉ image₂ Nat.add A A ∪ image₂ Nat.add (U \ A) (U \ A))

theorem mode_count {n d s : ℕ} (hd : d+1 = 2*n) (hs : s ≤ 2*d) (same : Bool) :
    let k := min s (2*d-s) / 2
    (oneMode (range (d+1)) n s same).card ≤ 2^k * Nat.centralBinom (n-k) := by
  let k := min s (2*d-s) / 2
  let U := range (d+1)
  let l (i : ℕ) := (s-d)+i
  let r (i : ℕ) := min s d-i
  have facts (i : ℕ) (hi : i < k) : l i ∈ U ∧ r i ∈ U ∧ l i + r i = s := by
    simp only [U,mem_range,l,r,k] at *
    omega
  have property (A : Finset ℕ) (hA : A ∈ oneMode U n s same) :
      A ∈ U.powersetCard n ∧ ∀ i < k, (r i ∈ A ↔ (if same then l i ∈ A else l i ∉ A)) := by
    cases same
    · simp only [oneMode,Bool.false_eq_true,ite_false,mem_filter,mem_union,not_or] at hA
      refine ⟨hA.1,fun i hi ↦ ?_⟩
      obtain ⟨hl,hr,he⟩ := facts i hi
      constructor
      · intro hra hla
        exact hA.2.1 (he ▸ mem_image₂_of_mem hla hra)
      · by_contra! h
        exact hA.2.2 (he ▸ mem_image₂_of_mem (mem_sdiff.mpr ⟨hl,h.1⟩) (mem_sdiff.mpr ⟨hr,h.2⟩))
    · simp only [oneMode,ite_true,mem_filter] at hA
      refine ⟨hA.1,fun i hi ↦ ?_⟩
      obtain ⟨hl,hr,he⟩ := facts i hi
      constructor
      · intro hR
        by_contra hL
        exact hA.2 ((Nat.add_comm (r i) (l i) ▸ he) ▸ mem_image₂_of_mem hR (mem_sdiff.mpr ⟨hl,hL⟩))
      · intro hL
        by_contra hR
        exact hA.2 (he ▸ mem_image₂_of_mem hL (mem_sdiff.mpr ⟨hr,hR⟩))
  apply matching_bound (n-k) k l r U _ (by simp [U,k]; omega) n
      (fun A hA ↦ mem_powersetCard.mp (property A hA).1)
      (fun i hi ↦ ⟨(facts i hi).1,(facts i hi).2.1⟩)
  · intro i hi j hj h; dsimp [l] at h; omega
  · intro i hi j hj h; dsimp [r,k] at *; omega
  · intro i hi j hj; dsimp [l,r,k] at *; omega
  · intro i hi A hA B hB h
    rw [(property A hA).2 i hi,(property B hB).2 i hi]
    split <;> tauto

def weight (n k : ℕ) := 2^k * Nat.centralBinom (n-k)
def idx (d s : ℕ) := min s (2*d-s) / 2

theorem count_at {d n : ℕ} (hd : d+1 = 2*n) {s : ℕ} (hs : s ≤ 2*d) :
    let U := range (d+1)
    ((U.powersetCard n).filter (fun A ↦ s ∈ exceptional A (U \ A))).card ≤ 2 * weight n (idx d s) := by
  let U := range (d+1)
  have sub : (U.powersetCard n).filter (fun A ↦ s ∈ exceptional A (U \ A)) ⊆
      oneMode U n s true ∪ oneMode U n s false := by
    intro A h
    obtain ⟨hA,h⟩ := mem_filter.mp h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hA,(mem_sdiff.mp h).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hA,(mem_sdiff.mp h).2⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  exact h.trans (by rw [two_mul]; exact Nat.add_le_add (mode_count hd hs true) (mode_count hd hs false))

theorem weight_sum (n : ℕ) : ∑ k ∈ range (n+1), weight n k ≤ 3 * Nat.centralBinom n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have growth : 3 * Nat.centralBinom (n+1) ≤ Nat.centralBinom (n+2) := by
        have h := Nat.succ_mul_centralBinom_succ (n+1)
        have hh := Nat.mul_le_mul_right (Nat.centralBinom (n+1)) (show 3*(n+2) ≤ 2*(2*(n+1)+1) by omega)
        by_contra! hlt
        have hbad := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < n+2)
        nlinarith only [h,hh,hbad]
      have weight_step (k : ℕ) : weight (n+2) (k+1) = 2 * weight (n+1) k := by
        simp [weight,pow_succ, Nat.succ_sub_succ_eq_sub]
        ring
      rw [sum_range_succ',show weight (n+2) 0 = Nat.centralBinom (n+2) by simp [weight]]
      simp_rw [weight_step]
      rw [← mul_sum]
      change 2 * (∑ k ∈ range (n+1+1), weight (n+1) k) + (n+2).centralBinom ≤ 3 * (n+2).centralBinom
      omega

theorem sum_by_index (d n : ℕ) (hd : d+1 = 2*n) :
    (∑ s ∈ range (2*d+1), weight n (idx d s)) ≤ 4 * ∑ k ∈ range (n+1), weight n k := by
  let S := range (2*d+1)
  let K := range (n+1)
  have hmap (s : ℕ) (hs : s ∈ S) : idx d s ∈ K := by simp only [S,mem_range] at hs; simp [K,idx]; omega
  change ∑ s ∈ S, _ ≤ 4 * ∑ k ∈ K, _
  rw [← sum_fiberwise_of_maps_to' hmap, mul_sum]
  apply sum_le_sum
  intro k hk
  have hf : S.filter (fun s ↦ idx d s = k) ⊆ {2*k,2*k+1,2*d-2*k,2*d-(2*k+1)} := by
    intro s hs
    obtain ⟨hs0, he⟩ := mem_filter.mp hs
    have hs' := mem_range.mp hs0
    change min s (2*d-s) / 2 = k at he
    simp only [mem_insert,mem_singleton]
    omega
  have h4 : ({2*k,2*k+1,2*d-2*k,2*d-(2*k+1)} : Finset ℕ).card ≤ 4 := by
    calc
      _ ≤ _ := card_insert_le ..
      _ ≤ _ := Nat.add_le_add_right (card_insert_le ..) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) 1) 1
      _ = 4 := by simp
  simpa using Nat.mul_le_mul_right (weight n k) ((card_le_card hf).trans h4)

theorem expected_le (n : ℕ) (hn : 0 < n) : expected n ≤ 24 := by
  let d := 2*n-1
  let U := range (2*n)
  let F := U.powersetCard n
  let S := range (2*d+1)
  have hd : d+1 = 2*n := by dsimp [d]; omega
  have inS (A : Finset ℕ) (hA : A ∈ F) : exceptional A (U \ A) ⊆ S := by
    have hA' : A ⊆ U := (mem_powersetCard.mp hA).1
    have addIn (E G : Finset ℕ) (hE : E ⊆ U) (hG : G ⊆ U) : image₂ Nat.add E G ⊆ S := by
      rintro _ h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp h
      have ha' := mem_range.mp (hE ha)
      have hb' := mem_range.mp (hG hb)
      apply mem_range.mpr
      change a+b < 2*d+1
      omega
    intro s h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp (mem_sdiff.mp h).1 with h|h
      · exact addIn _ _ hA' hA' h
      · exact addIn _ _ sdiff_subset sdiff_subset h
    · exact addIn _ _ hA' sdiff_subset (mem_sdiff.mp h).1
  have sumBound : (∑ A ∈ F, (exceptional A (U \ A)).card) ≤ 24 * Nat.centralBinom n := by
    have hcount (A : Finset ℕ) (hA : A ∈ F) : (exceptional A (U \ A)).card =
        ∑ s ∈ S, if s ∈ exceptional A (U \ A) then (1 : ℕ) else 0 := by
      rw [sum_boole]
      congr 1
      ext s
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨inS A hA h,h⟩,And.right⟩
    calc
      _ = ∑ A ∈ F, ∑ s ∈ S, if s ∈ exceptional A (U \ A) then (1 : ℕ) else 0 := sum_congr rfl hcount
      _ = ∑ s ∈ S, (F.filter (fun A ↦ s ∈ exceptional A (U \ A))).card := by
        rw [sum_comm]; simp [sum_boole]
      _ ≤ ∑ s ∈ S, 2 * weight n (idx d s) := by
        apply sum_le_sum
        intro s hs
        have h := count_at hd (s := s) (by have := mem_range.mp hs; omega)
        simpa [U,F,hd] using h
      _ ≤ _ := by
        rw [← mul_sum]
        have h := sum_by_index d n hd
        have h' := weight_sum n
        change 2 * (∑ s ∈ range (2*d+1), _) ≤ _
        omega
  have size : F.card = Nat.centralBinom n := by simp [F,U,Nat.centralBinom_eq_two_mul_choose]
  change (∑ A ∈ F, ((exceptional A (U \ A)).card : ℝ)) / F.card ≤ 24
  rw [size, div_le_iff₀ (by exact_mod_cast Nat.centralBinom_pos n)]
  exact_mod_cast sumBound

end OMA.S_mo_448683.Proof

open OMA.S_mo_448683.Proof

theorem OMA.solution : type_of% @OMA.S_mo_448683.main := by
  apply Asymptotics.IsBigO.of_bound 24
  apply Filter.Eventually.of_forall
  intro n
  have hn : 0 ≤ expected (n+1) := by unfold expected; positivity
  simpa [Real.norm_of_nonneg hn] using expected_le (n+1) (by omega)

