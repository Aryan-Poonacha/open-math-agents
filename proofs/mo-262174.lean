import OMAStatements.S_mo_262174

open Polynomial Filter Topology OMA.S_mo_262174

namespace FixedHeight

lemma degree_check (N m : ℕ) (a : Fin m → Fin (2*N+1)) :
    poly N m a ≠ 0 ∧ (poly N m a).natDegree = m := by
  induction m with
  | zero => simp [poly]
  | succ m ih =>
    have hi := ih (fun i => a i.succ)
    have hd : (poly N (m+1) a).natDegree = m+1 := by
      rw [poly, natDegree_C_add, natDegree_X_mul hi.1, hi.2]
    exact ⟨fun hz => by simp [hz] at hd, hd⟩

lemma card_gal (p : ℚ[X]) : Nat.card p.Gal ≤ p.natDegree.factorial := by
  let _ : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have h := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)
  rw [Nat.card_perm] at h
  exact h.trans (Nat.factorial_le (p.ncard_rootSet_le p.SplittingField))

lemma no_full (N m : ℕ) (hm : 0 < m) (a : Fin (m+1) → Fin (2*N+1))
    (hf : Nonempty ((poly N (m+1) a).Gal ≃* Equiv.Perm (Fin (m+1)))) :
    a 0 ≠ (⟨N, by omega⟩ : Fin (2*N+1)) := by
  intro hz
  obtain ⟨e⟩ := hf
  let p := poly N m (fun i => a i.succ)
  have he : poly N (m+1) a = X*p := by simp [poly, hz, p]
  have h := Nat.card_congr e.toEquiv
  rw [he, Nat.card_perm, Nat.card_fin] at h
  have hle := Nat.card_le_card_of_injective _ (Gal.restrictProd_injective (X : ℚ[X]) p)
  rw [Nat.card_prod, (show Nat.card (X : ℚ[X]).Gal = 1 from Nat.card_unique), one_mul, h] at hle
  have hp : p.natDegree = m := (degree_check N m _).2
  have hh := (hle.trans (card_gal p))
  rw [hp] at hh
  exact (Nat.factorial_lt_of_lt hm (Nat.lt_succ_self m)).not_ge hh

lemma count_le (N m : ℕ) (hm : 0 < m) : count N (m+1) ≤ (2*N)*(2*N+1)^m := by
  classical
  let z : Fin (2*N+1) := ⟨N, by omega⟩
  let A := {a : Fin (m+1) → Fin (2*N+1) // Nonempty ((poly N (m+1) a).Gal ≃* Equiv.Perm (Fin (m+1)))}
  let split (a : A) : {c : Fin (2*N+1) // c ≠ z} × (Fin m → Fin (2*N+1)) :=
    (⟨a.val 0, no_full N m hm a.val a.property⟩, fun i => a.val i.succ)
  have hinj : Function.Injective split := by
    intro a b he
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun v => v.1.val) he
    · exact congrArg (fun v => v.2 j) he
  have hb := Nat.card_le_card_of_injective split hinj
  have hcnt : Fintype.card {c : Fin (2*N+1) // c ≠ z} = 2*N := by
    simp [Fintype.card_subtype_compl]
  simpa [count, A, Nat.card_prod, Nat.card_eq_fintype_card, hcnt] using hb

end FixedHeight

theorem OMA.solution : type_of% @OMA.S_mo_262174.main := by
  intro N _ h
  let b : ℝ := 2 * (N : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hlim : (1 : ℝ) ≤ (2*(N : ℝ))/b := by
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hc := FixedHeight.count_le N m (by omega)
    have hc' : (count N (m+1) : ℝ) ≤ 2*(N : ℝ)*b^m := by
      dsimp [b]
      exact_mod_cast hc
    change (count N (m+1) : ℝ)/b^(m+1) ≤ _
    rw [div_le_div_iff₀ (pow_pos hb _) hb, pow_succ]
    calc
      _ ≤ (2*(N : ℝ)*b^m)*b := mul_le_mul_of_nonneg_right hc' hb.le
      _ = _ := by ring
  rw [le_div_iff₀ hb] at hlim
  dsimp [b] at hlim
  linarith
