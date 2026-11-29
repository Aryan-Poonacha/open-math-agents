import OMAStatements.S_oeis_a340874

open OMA.S_oeis_a340874

namespace PrimeMatrixProof

def offsets : Finset ℕ := {0,4,10,22,24,30,34,36,42}
def enlarged : Finset ℕ := {0,4,10,22,24,30,34,36,42,210,1260,1470,1890,2100}

lemma admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ h ∈ enlarged, h % p ≠ r := by
  by_cases hs : p < 15
  · have tab : ∀ q : Fin 15, q.val.Prime →
        ∃ r : Fin q.val, ∀ h ∈ enlarged, h % q.val ≠ r.val := by decide
    obtain ⟨r, hr⟩ := tab ⟨p,hs⟩ hp
    exact ⟨r, r.isLt, hr⟩
  · by_contra! hall
    have hsub : Finset.range p ⊆ enlarged.image (· % p) := by
      intro r hr
      obtain ⟨h, he, hx⟩ := hall r (Finset.mem_range.mp hr)
      exact Finset.mem_image.mpr ⟨h, he, hx⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hc : enlarged.card = 14 := by decide
    simp only [Finset.card_range, hc] at hcard
    omega

lemma isolated (x : ℕ) (hx : 13 < x) (he : ∀ e ∈ enlarged, (x+e).Prime)
    (t : ℕ) (ht : t < 43) : (x+t).Prime ↔ t ∈ offsets := by
  constructor
  · intro hprime
    by_contra hn
    -- Every omitted offset is obstructed by a divisor at most thirteen.
    have cert : ∀ u : Fin 43, u.val ∉ offsets →
        ∃ q : Fin 14, 1 < q.val ∧ ∀ r : Fin q.val,
          (r.val + u.val) % q.val = 0 ∨ ∃ e ∈ enlarged, (r.val + e) % q.val = 0 := by decide
    obtain ⟨q,hq,hr⟩ := cert ⟨t,ht⟩ hn
    have impossible (e : ℕ) (hpe : (x+e).Prime) (hm : (x % q.val + e) % q.val = 0) : False := by
      have hd : q.val ∣ x + e := Nat.dvd_of_mod_eq_zero (by simpa [Nat.add_mod] using hm)
      rcases (Nat.dvd_prime hpe).mp hd with h | h <;> have := q.isLt <;> omega
    rcases hr ⟨x % q.val, Nat.mod_lt _ (by omega)⟩ with h | ⟨e, hmem, h⟩
    · exact impossible t hprime h
    · exact impossible e (he e hmem) h
  · exact fun h => he t ((show offsets ⊆ enlarged by decide) h)

def indexOffset : Matrix (Fin 3) (Fin 3) ℕ := !![0,4,10;22,24,30;34,36,42]

lemma block_eq (x : ℕ) (hx : 13 < x) (he : ∀ e ∈ enlarged, (x+e).Prime) :
    primeMatrix (Nat.count Nat.Prime x + 1) = pattern x := by
  have hlookup : ∀ i j : Fin 3, indexOffset i j ∈ offsets ∧ indexOffset i j < 43 ∧
      Nat.count (· ∈ offsets) (indexOffset i j) = 3 * i.val + j.val := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hnth (i j : Fin 3) : Nat.nth Nat.Prime (Nat.count Nat.Prime x + (3 * i.val + j.val)) =
      x + indexOffset i j := by
    obtain ⟨hin,hlt,hcount⟩ := hlookup i j
    have hp := (isolated x hx he _ hlt).mpr hin
    have ht : Nat.count (fun t => (x+t).Prime) (indexOffset i j) =
        Nat.count (· ∈ offsets) (indexOffset i j) := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      apply Finset.filter_congr
      intro a ha
      exact isolated x hx he a ((Finset.mem_range.mp ha).trans hlt)
    have h := Nat.nth_count hp
    rwa [Nat.count_add, ht, hcount] at h
  ext i j
  simp only [primeMatrix, Nat.add_sub_cancel, Nat.add_assoc]
  rw [hnth, Nat.cast_add]
  fin_cases i <;> fin_cases j <;> simp [indexOffset, pattern]

end PrimeMatrixProof

theorem OMA.solution : type_of% @OMA.S_oeis_a340874.main := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨x,hx,he⟩ := h PrimeMatrixProof.enlarged PrimeMatrixProof.admissible (max 13 (Nat.nth Nat.Prime B))
    have h₁ : 13 < x := (le_max_left _ _).trans_lt hx
    have h₂ : Nat.nth Nat.Prime B < x := (le_max_right _ _).trans_lt hx
    have hp : x.Prime := by simpa using he 0 (by decide)
    have hj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      (show Nat.nth Nat.Prime B < Nat.nth Nat.Prime (Nat.count Nat.Prime x) by rwa [Nat.nth_count hp])
    exact ⟨_, ⟨Nat.succ_pos _, x, PrimeMatrixProof.block_eq x h₁ he⟩, by omega⟩
  · intro k x _ h
    rw [h, pattern, Matrix.det_fin_three]
    simp
    ring
