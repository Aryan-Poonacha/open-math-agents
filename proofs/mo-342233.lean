import OMAStatements.S_mo_342233

/-!
Proof. Take n = 2 and F the field with four elements. Pick α in F other than 0 and 1; then α and
α + 1 form a basis over F_2 and α + (α + 1) = 1. Embed F in F_2^4 by

  u α + v (α + 1) ↦ (u, u, v, v).

The map is linear and injective, and any two images have dot product u u' + u u' + v v' + v v' = 0,
so (I) holds. The weights are |0| = 0, |1| = 4 and |α| = |α + 1| = 2. A field automorphism fixes 0
and 1 and sends the other two elements to elements other than 0 and 1, so (II) holds.

(III) fails: if multiplication by b preserves | |, then |b| = |b · 1| = |1| = 4, so b = 1. A basis
with two elements cannot have both elements equal to 1.

`core` does the construction for any field of dimension 2 over F_2 in which x + x = 0, given such
an α; the last theorem applies it to `GaloisField 2 2`.
-/

open Module

theorem wt_formula : ∀ a b : ZMod 2,
    (Finset.univ.filter (fun i : Fin 4 => (![a, a, b, b] : Fin 4 → ZMod 2) i ≠ 0)).card =
      (if a = 0 then 0 else 2) + (if b = 0 then 0 else 2) := by decide

theorem zmod2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide

theorem orth2 : ∀ a b c d : ZMod 2, a * c + a * c + b * d + b * d = 0 := by decide

theorem core (F : Type) [Field F] [Algebra (ZMod 2) F] (h2 : ∀ x : F, x + x = 0)
    (hfr : Module.finrank (ZMod 2) F = 2) (α : F) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ w : F → ℤ,
      (∃ (m : ℕ) (e : F →ₗ[ZMod 2] (Fin m → ZMod 2)),
        Function.Injective e ∧
        (∀ x : F, w x = ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
        (∀ x y : F, (∑ i : Fin m, e x i * e y i) = 0)) ∧
      (∀ (σ : F ≃+* F) (x : F), w (σ x) = w x) ∧
      (∀ y : F, w y = 4 → y = 1) ∧ w 1 = 4 := by
  have hsum : α + (α + 1) = 1 := by rw [← add_assoc, h2 α, zero_add]
  have hli : LinearIndependent (ZMod 2) ![α, α + 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases zmod2 s with rfl | rfl <;> rcases zmod2 t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exfalso
      rw [zero_smul, one_smul, zero_add] at hst
      apply hα1
      calc α = (α + 1) + 1 := by rw [add_assoc, h2 1, add_zero]
        _ = 1 := by rw [hst, zero_add]
    · exfalso
      rw [one_smul, zero_smul, add_zero] at hst
      exact hα0 hst
    · exfalso
      rw [one_smul, one_smul, hsum] at hst
      exact one_ne_zero hst
  obtain ⟨b, hb0, hb1⟩ : ∃ b : Basis (Fin 2) (ZMod 2) (F),
      b 0 = α ∧ b 1 = α + 1 :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfr]), by simp, by simp⟩
  have hx : ∀ x : F, x = b.coord 0 x • α + b.coord 1 x • (α + 1) := fun x => by
    have h := b.sum_repr x
    rw [Fin.sum_univ_two, hb0, hb1] at h
    exact h.symm
  have h00 : ∀ x : F, b.coord 0 x = 0 → b.coord 1 x = 0 → x = 0 := fun x p q => by
    rw [hx x, p, q, zero_smul, zero_smul, add_zero]
  have h11 : ∀ x : F, b.coord 0 x = 1 → b.coord 1 x = 1 → x = 1 := fun x p q => by
    rw [hx x, p, q, one_smul, one_smul, hsum]
  have h1eq : (1 : F) = b 0 + b 1 := by rw [hb0, hb1, hsum]
  have c01 : b.coord 0 1 = 1 := by rw [h1eq]; simp [Basis.coord_apply]
  have c11 : b.coord 1 1 = 1 := by rw [h1eq]; simp [Basis.coord_apply]
  obtain ⟨e, he⟩ : ∃ e : F →ₗ[ZMod 2] (Fin 4 → ZMod 2),
      ∀ x, e x = ![b.coord 0 x, b.coord 0 x, b.coord 1 x, b.coord 1 x] :=
    ⟨LinearMap.pi ![b.coord 0, b.coord 0, b.coord 1, b.coord 1], fun x => by
      funext i
      fin_cases i <;> rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : F → ℤ, ∀ x, w x =
      ((Finset.univ.filter (fun i : Fin 4 => e x i ≠ 0)).card : ℤ) := ⟨_, fun _ => rfl⟩
  have hw : ∀ x, w x = (if b.coord 0 x = 0 then 0 else 2) + (if b.coord 1 x = 0 then 0 else 2) := by
    intro x
    rw [hwdef, he x, wt_formula]
    push_cast
    split_ifs <;> simp
  have hmid : ∀ y : F, y ≠ 0 → y ≠ 1 → w y = 2 := by
    intro y hy0 hy1
    rw [hw]
    rcases zmod2 (b.coord 0 y) with p | p <;> rcases zmod2 (b.coord 1 y) with q | q
    · exact absurd (h00 y p q) hy0
    · simp [p, q]
    · simp [p, q]
    · exact absurd (h11 y p q) hy1
  have h4 : ∀ y : F, w y = 4 → y = 1 := by
    intro y hy
    rw [hw] at hy
    rcases zmod2 (b.coord 0 y) with p | p <;> rcases zmod2 (b.coord 1 y) with q | q
    · simp [p, q] at hy
    · simp [p, q] at hy
    · simp [p, q] at hy
    · exact h11 y p q
  have hw1 : w 1 = 4 := by rw [hw, c01, c11]; norm_num
  have hI : ∃ (m : ℕ) (e : F →ₗ[ZMod 2] (Fin m → ZMod 2)),
      Function.Injective e ∧
      (∀ x : F, w x =
        ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
      (∀ x y : F, (∑ i : Fin m, e x i * e y i) = 0) := by
    refine ⟨4, e, (injective_iff_map_eq_zero e).mpr fun x hx0 => ?_, hwdef, fun x y => ?_⟩
    · rw [he x] at hx0
      have p := congrFun hx0 0
      have q := congrFun hx0 2
      exact h00 x p q
    · rw [he x, he y, Fin.sum_univ_four]
      exact orth2 _ _ _ _
  have hII : ∀ (σ : F ≃+* F) (x : F),
      w (σ x) = w x := by
    intro σ x
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]
    by_cases hx1 : x = 1
    · rw [hx1, map_one]
    rw [hmid x hx0 hx1, hmid (σ x) (fun h => hx0 ((map_eq_zero_iff σ σ.injective).mp h))
      (fun h => hx1 ((map_eq_one_iff σ σ.injective).mp h))]
  exact ⟨w, hI, hII, h4, hw1⟩

theorem OMA.solution : type_of% @OMA.S_mo_342233.main := by
  intro H
  have inst : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  have hcard : 2 < Fintype.card (GaloisField 2 2) := by
    have h := GaloisField.card 2 2 (by norm_num)
    rw [Nat.card_eq_fintype_card] at h
    omega
  obtain ⟨α, hα0, hα1⟩ : ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hcard
    by_contra h
    have h' : ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 := fun x => by
      by_contra hx
      exact h ⟨x, fun h0 => hx (Or.inl h0), fun h1 => hx (Or.inr h1)⟩
    rcases h' a with ha | ha <;> rcases h' b with hb | hb <;> rcases h' c with hc | hc
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)
    · exact hac (ha.trans hc.symm)
    · exact hbc (hb.trans hc.symm)
    · exact hbc (hb.trans hc.symm)
    · exact hac (ha.trans hc.symm)
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)
  obtain ⟨w, hI, hII, h4, hw1⟩ := core (GaloisField 2 2)
    (fun x => CharTwo.add_self_eq_zero x) hfr α hα0 hα1
  obtain ⟨b', -, hmul⟩ := H 2 (by norm_num) (GaloisField 2 2) hfr w hI hII
  have e0 := hmul 0 1
  have e1 := hmul 1 1
  rw [mul_one, hw1] at e0 e1
  have := b'.injective ((h4 _ e0).trans (h4 _ e1).symm)
  exact absurd this (by decide)
