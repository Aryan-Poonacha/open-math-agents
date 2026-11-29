import OMAStatements.S_mo_279592

noncomputable section

namespace RadixConstruction

open Polynomial
open scoped Polynomial

private abbrev P := (ZMod 2)[X]
private def B : P := X^2 + X + 1
private def D : P := X^3 + X + 1
private abbrev R := Localization.Away D
private abbrev emb := algebraMap P R

private theorem degB : B.natDegree = 2 := by
  have h : ((X : P)^2 + X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  rw [B, natDegree_add_eq_left_of_natDegree_lt (by simp [h]), h]

private theorem twoP : (2 : P) = 0 := CharP.cast_eq_zero P 2

private theorem evalD (t : ZMod 2) : D.eval t = 1 := by
  simp only [D, eval_add, eval_pow, eval_X, eval_one]
  exact (by decide : ∀ v : ZMod 2, v^3 + v + 1 = 1) t

private theorem Dne : D ≠ 0 := by
  intro h
  have := evalD 0
  simp [h] at this

private theorem domainR : IsDomain R := Localization.Away.isDomain Dne

private theorem embB_nonunit : ¬ IsUnit (emb B) := by
  intro hu
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := R) D).mp hu
  have hcop : IsCoprime B D := by
    refine ⟨X^2, X+1, ?_⟩
    unfold B D
    ring_nf
    simp [twoP]
  have h := natDegree_eq_zero_of_isUnit (hcop.pow_right.isUnit_of_dvd hk)
  rw [degB] at h
  contradiction

private theorem modulus (A H : P) : H ∣ A - A % H := by
  exact ⟨A / H, by linear_combination -(EuclideanDomain.mod_add_div A H)⟩

private theorem specialDigits (A : P) :
    ∃ T : P, B ∣ A - T ∧ (T = 0 ∨ IsUnit (emb T)) := by
  let T := A % B
  have hT : T.natDegree ≤ 1 := by
    have h := natDegree_mod_lt A (q := B) (by rw [degB]; decide)
    rw [degB] at h
    exact Nat.le_of_lt_succ h
  obtain ⟨p, q, hpq⟩ := exists_eq_X_add_C_of_natDegree_le_one hT
  have hv : ∃ V : P, B ∣ T - V ∧ (V = 0 ∨ IsUnit (emb V)) := by
    rw [hpq]
    have bits (v : ZMod 2) : v = 0 ∨ v = 1 := (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) v
    rcases bits p with h | h <;> rw [h]
    · rcases bits q with h | h <;> rw [h]
      · exact ⟨0, by simp, Or.inl rfl⟩
      · exact ⟨1, by simp, Or.inr (by simp)⟩
    · rcases bits q with h | h <;> rw [h]
      · refine ⟨D, ⟨X+1, ?_⟩, Or.inr (IsLocalization.Away.algebraMap_isUnit D)⟩
        simp [B, D]
        ring_nf
        simp [twoP, sub_eq_add_neg, CharTwo.neg_eq]
      · refine ⟨D^2, ⟨X^4 + X^3 + X, ?_⟩, Or.inr ?_⟩
        · simp [B, D]
          ring_nf
          simp [twoP, sub_eq_add_neg, CharTwo.neg_eq]
        · rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit D).pow 2
  obtain ⟨V, hV, hv⟩ := hv
  exact ⟨V, by simpa [T] using dvd_add (modulus A B) hV, hv⟩

private theorem representation (s : R) : ∃ (A : P) (u : Rˣ), s = emb A * u := by
  obtain ⟨n, A, h⟩ := IsLocalization.Away.surj D s
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := R) D n
  exact ⟨A, u⁻¹, by rw [← h, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩

private noncomputable def cost (H : P) : ℕ := if H = B then 1 else H.natDegree
private def candidates (y : R) : Set ℕ := {k | ∃ H : P, H ≠ 0 ∧ y ∣ emb H ∧ k = cost H}
private noncomputable def rank (y : R) : ℕ := by
  classical
  exact if y = 0 then 0 else sInf (candidates y) + 1

private theorem rank_zero : rank 0 = 0 := by simp [rank]

private theorem rank_le {y : R} {H : P} (hn : H ≠ 0) (hd : y ∣ emb H) :
    rank y ≤ cost H + 1 := by
  classical
  by_cases hy : y = 0
  · simp [hy, rank]
  · rw [rank, if_neg hy]
    exact Nat.add_le_add_right (Nat.sInf_le (s := candidates y) ⟨H, hn, hd, rfl⟩) 1

private theorem minimizing {y : R} (hy : y ≠ 0) :
    ∃ H : P, H ≠ 0 ∧ y ∣ emb H ∧ rank y = cost H + 1 := by
  classical
  obtain ⟨A, u, hu⟩ := representation y
  have hA : A ≠ 0 := by intro h; simp [h] at hu; exact hy hu
  have hd : y ∣ emb A := ⟨↑u⁻¹, by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
  obtain ⟨H, hn, hd, he⟩ := Nat.sInf_mem (s := candidates y) ⟨cost A, A, hA, hd, rfl⟩
  exact ⟨H, hn, hd, by simp [rank, hy, he]⟩

private theorem rank_of_unit {y : R} (hy : IsUnit y) : rank y ≤ 1 := by
  have h1 : (1 : P) ≠ B := by intro h; have := degB; simp [← h] at this
  simpa [cost, h1] using rank_le (y := y) (H := 1) one_ne_zero hy.dvd

private theorem small_is_unit {y : R} (hy : y ≠ 0) (h : rank y < 2) : IsUnit y := by
  obtain ⟨H, hH, hd, he⟩ := minimizing hy
  have hcost : cost H = 0 := by omega
  have hdeg : H.natDegree = 0 := by
    unfold cost at hcost
    split at hcost <;> omega
  have hC := eq_C_of_natDegree_eq_zero hdeg
  have hcoeff : H.coeff 0 ≠ 0 := by intro h; exact hH (by simpa [h] using hC)
  apply isUnit_of_dvd_unit hd
  apply IsUnit.map emb
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hcoeff).map C

private theorem rank_mul (y z : R) (hz : z ≠ 0) : rank y ≤ rank (y*z) := by
  let := domainR
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨H, hH, hd, he⟩ := minimizing (mul_ne_zero hy hz)
  exact he ▸ rank_le hH ((dvd_mul_right y z).trans hd)

private theorem division (s y : R) (hy : y ≠ 0) :
    ∃ q : R, rank (s - y*q) < rank y := by
  classical
  obtain ⟨A, u, hs⟩ := representation s
  obtain ⟨H, hH, hd, he⟩ := minimizing hy
  have small : ∃ T : P, H ∣ A - T ∧ rank (emb T * u) < rank y := by
    by_cases h : H = B
    · subst H
      obtain ⟨T, ht, hT⟩ := specialDigits A
      refine ⟨T, ht, ?_⟩
      rw [he, cost, if_pos rfl]
      rcases hT with rfl | hu
      · simp [rank_zero]
      · exact Nat.lt_succ_of_le (rank_of_unit (hu.mul u.isUnit))
    · let T := A % H
      refine ⟨T, modulus A H, ?_⟩
      by_cases hT : T = 0
      · simp [hT, rank_zero, he]
      have hlt : T.natDegree < H.natDegree :=
        natDegree_lt_natDegree hT (degree_mod_lt A hH)
      have hc : cost T ≤ T.natDegree := by
        by_cases htb : T = B
        · simp [htb, cost, degB]
        · simp [cost, htb]
      have hr := rank_le (y := emb T * u) hT
        (show emb T * u ∣ emb T from ⟨↑u⁻¹, by simp [mul_assoc]⟩)
      rw [he, cost, if_neg h]
      omega
  obtain ⟨T, ht, hlt⟩ := small
  obtain ⟨v, hv⟩ := hd.trans (map_dvd emb ht)
  refine ⟨v * u, ?_⟩
  rw [map_sub] at hv
  have hrem : s - y * (v * ↑u) = emb T * u := by rw [hs, ← mul_assoc, ← hv]; ring
  rwa [hrem]

private noncomputable abbrev domainStructure : EuclideanDomain R := by
  classical
  let := domainR
  let q (s y : R) := if h : y = 0 then 0 else (division s y h).choose
  exact {
    quotient := q
    quotient_zero := fun _ => by simp [q]
    remainder := fun s y => s - y * q s y
    quotient_mul_add_remainder_eq := fun s y => by ring
    r := fun x y => rank x < rank y
    r_wellFounded := (measure rank).wf
    remainder_lt := fun s {y} hy => by
      simpa only [q, dif_neg hy] using (division s y hy).choose_spec
    mul_left_not_lt := fun x {y} hy => (rank_mul x y hy).not_gt }

private noncomputable def observe (t : ZMod 2) : R →+* ZMod 2 :=
  IsLocalization.Away.lift D (g := evalRingHom t) (by
    change IsUnit (D.eval t)
    rw [evalD]
    exact isUnit_one)

private theorem observe_emb (t : ZMod 2) (H : P) : observe t (emb H) = H.eval t :=
  IsLocalization.Away.lift_eq _ _ _

private theorem base_value (t : ZMod 2) : observe t (emb B) = 1 := by
  rw [observe_emb]
  simp only [B, eval_add, eval_pow, eval_X, eval_one]
  exact (by decide : ∀ x : ZMod 2, x^2 + x + 1 = 1) t

private theorem obstruction :
    ∃ a b : R, a ≠ 0 ∧ ¬ IsUnit a ∧ b ≠ 0 ∧ ¬ IsUnit b ∧
      ¬ ∃ (n : ℕ) (r : Fin (n+1) → R),
        (∀ i, rank (r i) < rank b) ∧ a = ∑ i, r i * b^(i : ℕ) := by
  have hx (t : ZMod 2) : observe t (emb X) = t := by rw [observe_emb, eval_X]
  have hB : B ≠ 0 := by intro h; have := degB; simp [h] at this
  have hb := rank_le (y := emb B) hB (dvd_refl _)
  have hbd : rank (emb B) ≤ 2 := by simpa [cost] using hb
  refine ⟨emb X, emb B, ?_, ?_, ?_, embB_nonunit, ?_⟩
  · intro h
    simpa [h] using hx 1
  · intro hu
    have h := hu.map (observe 0)
    rw [hx] at h
    exact not_isUnit_zero h
  · intro h
    simpa [h] using base_value 0
  · rintro ⟨n, r, hd, hr⟩
    have eqd (i) : observe 0 (r i) = observe 1 (r i) := by
      by_cases h : r i = 0
      · simp [h]
      have hu := small_is_unit h ((hd i).trans_le hbd)
      have one (v : ZMod 2) (hv : IsUnit v) : v = 1 :=
        (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) v hv.ne_zero
      rw [one _ (hu.map _), one _ (hu.map _)]
    have hsame : observe 0 (emb X) = observe 1 (emb X) := by
      rw [hr, map_sum, map_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp [map_mul, map_pow, eqd i, base_value])
    rw [hx, hx] at hsame
    exact zero_ne_one hsame

end RadixConstruction

open RadixConstruction

theorem OMA.solution : type_of% @OMA.S_mo_279592.main :=
  ⟨R, domainStructure, rank, fun _ _ => Iff.rfl, obstruction⟩

end
