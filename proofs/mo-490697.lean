import OMAStatements.S_mo_490697

open OMA.S_mo_490697

namespace DifferenceBlocks

variable {F : Type*} [Field F] {ι : Type} {n : ℕ}

def headMap (L : (ι → F) ≃ₗ[F] (ι → F)) :
    ((Fin (n+1) × ι) → F) →ₗ[F] ((Fin (n+1) × ι) → F) where
  toFun x ji := if ji.1 = 0 then L (fun i => x (0,i)) ji.2 else x ji
  map_add' x y := by
    ext ⟨j,i⟩
    by_cases h : j = 0
    · simp only [h, if_pos, Pi.add_apply]
      exact congrFun (L.map_add (fun i => x (0,i)) (fun i => y (0,i))) i
    · simp [h]
  map_smul' c x := by
    ext ⟨j,i⟩
    by_cases h : j = 0
    · simp only [h, if_pos, Pi.smul_apply, RingHom.id_apply]
      exact congrFun (L.map_smul c (fun i => x (0,i))) i
    · simp [h]

lemma headMap_inverse (L : (ι → F) ≃ₗ[F] (ι → F)) (x : Fin (n+1) × ι → F) :
    headMap L.symm (headMap L x) = x := by
  funext ⟨j,i⟩
  by_cases h : j = 0 <;> simp [headMap,h]

def headEquiv (L : (ι → F) ≃ₗ[F] (ι → F)) :
    ((Fin (n+1) × ι) → F) ≃ₗ[F] ((Fin (n+1) × ι) → F) :=
  { headMap L with
    invFun := headMap L.symm
    left_inv := headMap_inverse L
    right_inv := headMap_inverse L.symm }

lemma power_closed (σ : F ≃+* F) (hσ : stronglyDifferenceClosed σ) (n : ℕ) :
    stronglyDifferenceClosed (σ ^ (n+1)) := by
  intro ι _ A B
  let J := Fin (n+1) × ι
  let turn := (finRotate (n+1)).prodCongr (Equiv.refl ι)
  let A' := headEquiv (n := n) A
  let B' := (headEquiv (n := n) B).trans (LinearEquiv.funCongrLeft F F turn)
  let P : (J → F) →ₗ[F] (ι → F) := LinearMap.funLeft F F (fun i => (0,i))
  have hP : Function.Surjective P := fun v => ⟨fun ji => v ji.2, rfl⟩
  let S : Set (J → F) := {z | ∀ ji, σ (A' z ji) = B' z ji}
  have hspan : Submodule.span F S = ⊤ := hσ J A' B'
  have hproj : Submodule.span F (P '' S) = ⊤ := by
    rw [← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr hP]
  apply top_unique
  rw [← hproj]
  apply Submodule.span_mono
  rintro _ ⟨z,hz,rfl⟩ i
  have step (j : Fin (n+1)) :
      σ (A' z (j,i)) = headEquiv B z (finRotate (n+1) j,i) := hz (j,i)
  have iter (k : ℕ) (hk : k ≤ n) :
      (σ ^ k) (A (P z) i) = A' z (⟨k,by omega⟩,i) := by
    induction k with
    | zero =>
      simp [A', headEquiv, headMap, P]
      rfl
    | succ k ih =>
      rw [pow_succ']
      change σ ((σ ^ k) (A (P z) i)) = _
      rw [ih (by omega), step, finRotate_of_lt (by omega)]
      have hn : (⟨k+1,by omega⟩ : Fin (n+1)) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      simp [A',headEquiv,headMap,hn]
  rw [pow_succ']
  change σ ((σ ^ n) (A (P z) i)) = _
  rw [iter n le_rfl, step, finRotate_last']
  simp [headEquiv,headMap,P]
  rfl

lemma inverse_closed (σ : F ≃+* F) (hs : stronglyDifferenceClosed σ) :
    stronglyDifferenceClosed σ⁻¹ := by
  intro ι _ A B
  convert hs ι B A using 2
  ext v
  change (∀ i, σ.symm (A v i) = B v i) ↔ ∀ i, σ (B v i) = A v i
  exact forall_congr' fun i => σ.symm_apply_eq.trans eq_comm

end DifferenceBlocks

theorem OMA.solution : type_of% @OMA.S_mo_490697.main := by
  intro F _ φ h d hd
  cases d with
  | ofNat n =>
    cases n with
    | zero => exact (hd rfl).elim
    | succ n =>
      change stronglyDifferenceClosed (φ ^ ((n+1 : ℕ) : ℤ))
      rw [zpow_natCast]
      exact DifferenceBlocks.power_closed φ h n
  | negSucc n =>
    simpa using DifferenceBlocks.inverse_closed _ (DifferenceBlocks.power_closed φ h n)
