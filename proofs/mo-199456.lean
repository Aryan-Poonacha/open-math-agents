import OMAStatements.S_mo_199456

namespace ML199456
open Finset OMA.S_mo_199456
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

def mon (s : Finset (Fin n)) (z : E n) : ℂ := ∏ j ∈ s, z j

private theorem monoDiff (s : Finset (Fin n)) (z : E n) : HasFDerivAt (mon s)
    (∑ j ∈ s, (∏ k ∈ s.erase j, z k) • EuclideanSpace.proj (𝕜 := ℂ) j) z :=
  HasFDerivAt.finsetProd (fun j _ => (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt)

private theorem pdMono (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    pd n i (mon s) = mon (s.erase i) := by
  funext z
  rw [pd, (monoDiff s z).fderiv]
  simp [mon, ContinuousLinearMap.sum_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    smul_eq_mul, mul_ite, hi]

private theorem takePartials (l : List (Fin n)) (hl : l.Nodup) (s : Finset (Fin n))
    (hs : l.toFinset ⊆ s) :
    l.foldr (fun i h => pd n i h) (mon s) = mon (s \ l.toFinset) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    have hit : i ∈ s \ l.toFinset := by
      exact Finset.mem_sdiff.mpr ⟨hs (by simp), by simpa using hi⟩
    rw [List.foldr_cons, ih (List.nodup_cons.mp hl).2 (fun j hj => hs (by simp [hj])), pdMono _ _ hit]
    congr 1
    ext j
    simp [and_comm, and_left_comm, and_assoc, not_or]

private theorem monBound (hn : 1 ≤ n) (z : E n) (hz : ‖z‖ ≤ 1) :
    ‖mon Finset.univ z‖ ≤ (1 / Real.sqrt n)^n := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have sums : ∑ i, ‖z i‖^2 ≤ 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg z]
  have am := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun i => ‖z i‖^2) (by intros; positivity) (by simpa using np) (by intros; positivity)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at am
  have upper := (am.trans (div_le_div_of_nonneg_right sums np.le))
  have out := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intros; positivity)) _) upper n
  rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at out
  have eq : (1 / Real.sqrt (n : ℝ))^2 = 1 / n := by
    rw [div_pow,one_pow,Real.sq_sqrt np.le]
  rw [← eq, Finset.prod_pow, pow_right_comm] at out
  rw [mon, norm_prod]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) out

open OMA.S_mo_199456 in
theorem sharp (n : ℕ) (hn : 1 ≤ n) (C : ℝ)
    (H : ∀ f : E n → ℂ, (∃ U : Set (E n), IsOpen U ∧ Metric.closedBall 0 1 ⊆ U ∧ DifferentiableOn ℂ f U) →
    ∀ α : Fin n → ℕ, ‖mpd n α f 0‖ / (∏ i, ((α i).factorial : ℝ)) ≤
    C^(∑ i, α i : ℕ) * sSup ((fun z => ‖f z‖) '' Metric.closedBall 0 1)) : Real.sqrt n ≤ C := by
  let j : Fin n := ⟨0,by omega⟩
  let α (i : Fin n) : ℕ := if i = j then 1 else 0
  have total : (∑ i, α i) = 1 := by simp [α]
  have hsone : sSup ((fun _ : E n => ‖(1 : ℂ)‖) '' Metric.closedBall 0 1) = 1 := by
    rw [(Metric.nonempty_closedBall.mpr (by norm_num : (0:ℝ) ≤ 1)).image_const]
    simp
  have hb := H (fun _ => 1) ⟨Set.univ,isOpen_univ,Set.subset_univ _,differentiableOn_const _⟩ α
  rw [total, pow_one, hsone, mul_one] at hb
  have hc : 0 ≤ C := le_trans (by positivity) hb
  have md : mpd n (fun _ => 1) (mon univ) 0 = 1 := by
    simpa [mpd, mon] using congrFun
      (takePartials (List.finRange n) (List.nodup_finRange n) univ (by simp)) 0
  have hp := H (mon univ) ⟨Set.univ,isOpen_univ,Set.subset_univ _, fun z _ => (monoDiff univ z).differentiableAt.differentiableWithinAt⟩ (fun _ => 1)
  simp only [md,norm_one,Nat.factorial_one,Nat.cast_one,Finset.prod_const_one,div_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hp
  simp only [Nat.cast_id, Real.rpow_natCast] at hp
  have hs : sSup ((fun z : E n => ‖mon univ z‖) '' Metric.closedBall 0 1) ≤ (1/Real.sqrt n)^n := by
    apply csSup_le
    · exact ⟨_,0,by simp,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact monBound hn z (by simpa using hz)
  have h := hp.trans (mul_le_mul_of_nonneg_left hs (pow_nonneg hc n))
  rw [← mul_pow, ← div_eq_mul_one_div] at h
  by_contra! hlt
  have den : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  exact (not_lt_of_ge h) (pow_lt_one₀ (div_nonneg hc den.le) ((div_lt_one den).mpr hlt) (by omega))

end ML199456

theorem OMA.solution : type_of% @OMA.S_mo_199456.main := ML199456.sharp
