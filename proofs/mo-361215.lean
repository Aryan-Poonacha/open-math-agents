import OMAStatements.S_mo_361215

namespace OMA.P_mo_361215

/-- A bound above every element of `A` and of every block of `F`. -/
def bd (F : Finset (Finset ℕ)) (A : Finset ℕ) : ℕ := (A ∪ F.biUnion id).sup id + 1

theorem lt_bd_left (F : Finset (Finset ℕ)) (A : Finset ℕ) {x : ℕ} (hx : x ∈ A) : x < bd F A :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hx))

theorem lt_bd_right (F : Finset (Finset ℕ)) (A : Finset ℕ) {Z : Finset ℕ} (hZ : Z ∈ F) {x : ℕ}
    (hx : x ∈ Z) : x < bd F A :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Z, hZ, hx⟩)))

/-- The new block: `A` together with `b - a` fresh points. -/
def blk (a b : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A ∪ Finset.Ico (bd F A) (bd F A + (b - a))

/-- No `a`-set lies in two blocks, and all blocks have `b` elements. -/
def Inv (a b : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ Y ∈ F, Y.card = b) ∧
    ∀ Y ∈ F, ∀ Z ∈ F, ∀ C : Finset ℕ, C.card = a → C ⊆ Y → C ⊆ Z → Y = Z

theorem blk_card {a b : ℕ} (hab : a < b) (F : Finset (Finset ℕ)) {A : Finset ℕ}
    (hA : A.card = a) : (blk a b F A).card = b := by
  unfold blk
  rw [Finset.card_union_of_disjoint, hA, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx hx2
    have h1 := lt_bd_left F A hx
    have h2 := (Finset.mem_Ico.mp hx2).1
    omega

/-- An `a`-set inside the new block and inside an old block is `A` itself. -/
theorem blk_old {a b : ℕ} (F : Finset (Finset ℕ)) {A : Finset ℕ} (hA : A.card = a)
    {Z : Finset ℕ} (hZ : Z ∈ F) {C : Finset ℕ} (hC : C.card = a) (h1 : C ⊆ blk a b F A)
    (h2 : C ⊆ Z) : A ⊆ Z := by
  have hCA : C ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp (h1 hx) with h | h
    · exact h
    · have h3 := lt_bd_right F A hZ (h2 hx)
      have h4 := (Finset.mem_Ico.mp h).1
      omega
  have hEq : C = A := Finset.eq_of_subset_of_card_le hCA (by rw [hA, hC])
  rw [← hEq]
  exact h2

theorem inv_insert {a b : ℕ} (hab : a < b) {F : Finset (Finset ℕ)} (hF : Inv a b F)
    {A : Finset ℕ} (hA : A.card = a) (hun : ∀ Y ∈ F, ¬ A ⊆ Y) :
    Inv a b (insert (blk a b F A) F) := by
  refine ⟨?_, ?_⟩
  · intro Y hY
    rcases Finset.mem_insert.mp hY with h | h
    · rw [h]
      exact blk_card hab F hA
    · exact hF.1 Y h
  · intro Y hY Z hZ C hC h1 h2
    rcases Finset.mem_insert.mp hY with hY' | hY'
    · rcases Finset.mem_insert.mp hZ with hZ' | hZ'
      · rw [hY', hZ']
      · rw [hY'] at h1
        exact absurd (blk_old F hA hZ' hC h1 h2) (hun Z hZ')
    · rcases Finset.mem_insert.mp hZ with hZ' | hZ'
      · rw [hZ'] at h2
        exact absurd (blk_old F hA hY' hC h2 h1) (hun Y hY')
      · exact hF.2 Y hY' Z hZ' C hC h1 h2

/-- One stage: cover the `a`-set `A`, keeping the invariant. -/
theorem stage {a b : ℕ} (hab : a < b) (F : Finset (Finset ℕ)) (hF : Inv a b F) (A : Finset ℕ) :
    ∃ F' : Finset (Finset ℕ), Inv a b F' ∧ F ⊆ F' ∧ (A.card = a → ∃ Y ∈ F', A ⊆ Y) := by
  by_cases hA : A.card = a
  · by_cases hc : ∃ Y ∈ F, A ⊆ Y
    · exact ⟨F, hF, Finset.Subset.refl F, fun _ => hc⟩
    · have hun : ∀ Y ∈ F, ¬ A ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
      exact ⟨insert (blk a b F A) F, inv_insert hab hF hA hun, Finset.subset_insert _ _,
        fun _ => ⟨blk a b F A, Finset.mem_insert_self _ _, Finset.subset_union_left⟩⟩
  · exact ⟨F, hF, Finset.Subset.refl F, fun h => absurd h hA⟩

/-- The stages, run along an enumeration `e` of all finite sets. -/
noncomputable def sq (a b : ℕ) (hab : a < b) (e : ℕ → Finset ℕ) :
    ℕ → {F : Finset (Finset ℕ) // Inv a b F}
  | 0 => ⟨∅, fun Y hY => absurd hY (Finset.notMem_empty Y),
      fun Y hY => absurd hY (Finset.notMem_empty Y)⟩
  | n + 1 => ⟨Classical.choose (stage hab (sq a b hab e n).1 (sq a b hab e n).2 (e n)),
      (Classical.choose_spec (stage hab (sq a b hab e n).1 (sq a b hab e n).2 (e n))).1⟩

theorem sq_succ_sub (a b : ℕ) (hab : a < b) (e : ℕ → Finset ℕ) (n : ℕ) :
    (sq a b hab e n).1 ⊆ (sq a b hab e (n + 1)).1 :=
  (Classical.choose_spec (stage hab (sq a b hab e n).1 (sq a b hab e n).2 (e n))).2.1

theorem sq_cover (a b : ℕ) (hab : a < b) (e : ℕ → Finset ℕ) (n : ℕ) (h : (e n).card = a) :
    ∃ Y ∈ (sq a b hab e (n + 1)).1, e n ⊆ Y :=
  (Classical.choose_spec (stage hab (sq a b hab e n).1 (sq a b hab e n).2 (e n))).2.2 h

theorem sq_mono (a b : ℕ) (hab : a < b) (e : ℕ → Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    (sq a b hab e m).1 ⊆ (sq a b hab e n).1 := by
  induction n with
  | zero =>
    have h0 : m = 0 := Nat.le_zero.mp h
    rw [h0]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · exact (ih (by omega)).trans (sq_succ_sub a b hab e n)
    · have h2 : m = n + 1 := by omega
      rw [h2]

end OMA.P_mo_361215

open OMA.P_mo_361215 in
theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ hab
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨{Y | ∃ n, Y ∈ (sq a b hab e n).1}, ?_, ?_⟩
  · rintro Y ⟨n, hn⟩
    exact (sq a b hab e n).2.1 Y hn
  · intro A hA
    obtain ⟨n, rfl⟩ := he A
    obtain ⟨Y, hY, hAY⟩ := sq_cover a b hab e n hA
    refine ⟨Y, ⟨⟨n + 1, hY⟩, hAY⟩, ?_⟩
    rintro Z ⟨⟨m, hZ⟩, hAZ⟩
    have h1 : Y ∈ (sq a b hab e (max (n + 1) m)).1 := sq_mono a b hab e (le_max_left _ _) hY
    have h2 : Z ∈ (sq a b hab e (max (n + 1) m)).1 := sq_mono a b hab e (le_max_right _ _) hZ
    exact (sq a b hab e (max (n + 1) m)).2.2 Z h2 Y h1 (e n) hA hAZ hAY
