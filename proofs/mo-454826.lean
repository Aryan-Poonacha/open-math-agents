import OMAStatements.S_mo_454826

namespace OMA.S_mo_454826
open Filter Set Topology

private noncomputable def term (H D s t : ℝ) := (s^H)⁻¹ * (t^H)⁻¹ * fbmTwist H D s t
private noncomputable def err (H x : ℝ) := x^H/2 + x^(1-H)

private theorem twice (H : ℝ) {t : ℝ} (ht : 0 < t) : t^(2*H) = (t^H)^2 := by
  rw [two_mul,Real.rpow_add ht,pow_two]

private theorem off {H D x t : ℝ} (hH : H < 1) (hx : 0 < x) (hx1 : x ≤ 1) (ht : 0 < t) :
    term H D (x*t) t ≤ err H x + D := by
  have pos := Real.rpow_pos_of_pos hx H
  have pos' := Real.rpow_pos_of_pos ht H
  have hp : (1-x)^ (2 : ℕ) ≤ (1-x)^(2*H) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge_of_imp (by linarith) (by linarith) (by norm_num; linarith)
    intro _; norm_num
  have small : 1-2*x ≤ (1-x)^(2*H) := by nlinarith [sq_nonneg x]
  have mul : x^(1-H)*x^H = x := by rw [← Real.rpow_add hx]; simp
  have ab : |x*t-t| = (1-x)*t := by rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) ht.le])];ring
  calc
    term H D (x*t) t = ((x^H)^2 + 1 - (1-x)^(2*H))/(2*x^H) + D := by
      unfold term fbmTwist
      rw [ab,Real.mul_rpow hx.le ht.le,Real.mul_rpow hx.le ht.le,Real.mul_rpow (sub_nonneg.mpr hx1) ht.le,twice H hx,twice H ht]
      field_simp [pos.ne',pos'.ne'] <;> ring
    _ ≤ err H x + D := by
      apply add_le_add_left
      rw [div_le_iff₀ (by positivity)]; unfold err
      nlinarith

private theorem sym (H D s t : ℝ) : term H D s t = term H D t s := by
  unfold term fbmTwist; rw [abs_sub_comm t s]; ring

private theorem diag {H : ℝ} (hH : 0 < H) (D : ℝ) {t : ℝ} (ht : 0 < t) : term H D t t = 1+D := by
  unfold term fbmTwist
  rw [sub_self,abs_zero,Real.zero_rpow (by positivity : 2*H ≠ 0),twice H ht]
  field_simp [(Real.rpow_pos_of_pos ht H).ne']; ring

private theorem exists_scale {H D : ℝ} (hh : 0 < H) (hu : H < 1) (hd : D < 0) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ err H q < -D/2 := by
  have hc : Continuous (err H) := by unfold err; fun_prop (disch := linarith)
  have hzero : err H 0 = 0 := by simp [err,Real.zero_rpow hh.ne', Real.zero_rpow (by linarith : 1-H ≠ 0)]
  have near : ∀ᶠ x in 𝓝 (0 : ℝ), err H x < -D/2 := hc.continuousAt.eventually_lt continuousAt_const (by rw [hzero]; linarith)
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have lt : ∀ᶠ x in 𝓝 (0:ℝ), x < 1 := gt_mem_nhds zero_lt_one
  exact (pos.and ((lt.and near).filter_mono nhdsWithin_le_nhds)).exists

end OMA.S_mo_454826

open OMA.S_mo_454826 in
theorem OMA.solution : type_of% @OMA.S_mo_454826.main := by
  rintro ⟨H,hp,hu,D,_,hd,psd⟩
  obtain ⟨q,hq,h1,he⟩ := exists_scale hp hu hd
  obtain ⟨m,hm⟩ := exists_nat_gt (-(2/D))
  let t (i : Fin m) := q^i.val
  have tp (i : Fin m) : 0 < t i := pow_pos hq _
  have bound {i j : Fin m} (h : i < j) : term H D (t j) (t i) ≤ err H q + D := by
    let x := q^(j.val-i.val)
    have hx : 0 < x := pow_pos hq _
    have hxq : x ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq.le h1.le (show 1 ≤ j.val-i.val by omega)
    have eq : t j = x * t i := by unfold t x; rw [←pow_add,Nat.sub_add_cancel (by omega : i.val ≤ j.val)]
    rw [eq]; refine (off hu hx (hxq.trans h1.le) (tp i)).trans (add_le_add_left ?_ _)
    unfold err
    exact add_le_add (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le hxq hp.le) (by norm_num)) (Real.rpow_le_rpow hx.le hxq (by linarith))
  have bnd (i j : Fin m) : term H D (t i) (t j) ≤ (if i=j then 1 else 0) + (err H q + D) := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [if_neg h.ne,zero_add,sym H D]; exact bound h
    · rw [if_pos rfl,diag hp D (tp i)]; have : 0 ≤ err H q := by unfold err; positivity
      linarith
    · rw [if_neg h.ne',zero_add]; exact bound h
  have pos := psd m t (fun i => ((t i)^H)⁻¹) (fun i => (tp i).le)
  change 0 ≤ ∑ i, ∑ j, term H D (t i) (t j) at pos
  have le := pos.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bnd i j)
  simp [Finset.sum_add_distrib] at le
  have big : (m : ℝ)*D < -2 := by
    have h := (lt_div_iff_of_neg hd).mp (show -(m:ℝ) < 2/D by linarith)
    linarith
  have mp : 0 < (m:ℝ) := by by_contra! h; have eq : (m : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg m); rw [eq,zero_mul] at big; linarith
  nlinarith [mul_lt_mul_of_pos_left he mp, mul_neg_of_pos_of_neg mp (show 1+(m:ℝ)*(err H q+D) < 0 by nlinarith [mul_lt_mul_of_pos_left he mp])]
