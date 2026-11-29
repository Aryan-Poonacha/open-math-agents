import OMAStatements.S_mo_150888

/-!
Proof. For 0 < v < w < 1 let R(v, w) = v (1 - w) / (w (1 - v)).

One step does not increase R (`step_RR`). Write h = h_p with -1 ≤ p ≤ 1. Then
  h(v) = v A,  1 - h(w) = (1 - w) B,  h(w) = w C,  1 - h(v) = (1 - v) E,
with A = 1 + p (1 - v), B = 1 - p w, C = 1 + p (1 - w), E = 1 - p v, all positive, and
A B - C E = -p² (w - v) ≤ 0. So R(h(v), h(w)) = R(v, w) · A B / (C E) ≤ R(v, w). Also
0 < h(v) < h(w) < 1.

By induction on the list (`eval_RR`), every composition g satisfies 0 < g(v) < g(w) < 1 and
R(g(v), g(w)) ≤ R(v, w). For v = 1/3, w = 2/3 this gives R(g(1/3), g(2/3)) ≤ 1/4.

Take f(x) = ((2x - 1)³ + 1) / 2, which is in ℱ, with f(1/3) = 13/27 and f(2/3) = 14/27. If g is
within 1/27 of f on [0, 1], then g(1/3) > 4/9 and g(2/3) < 5/9, so
R(g(1/3), g(2/3)) > (4/9)(4/9) / ((5/9)(5/9)) = 16/25 > 1/4. Contradiction.
-/

open OMA.S_mo_150888

/-- The ratio `v (1 - w) / (w (1 - v))`: the cross ratio of `0, v, w, 1`. -/
noncomputable def RR (v w : ℝ) : ℝ := v * (1 - w) / (w * (1 - v))

theorem factor_pos {p q : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hq1 : -1 < q) (hq2 : q < 1) :
    0 < 1 + p * q := by
  have h : |p * q| < 1 := by
    rw [abs_mul]
    calc |p| * |q| ≤ 1 * |q| :=
          mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hp1, hp2⟩) (abs_nonneg q)
      _ < 1 := by rw [one_mul]; exact abs_lt.mpr ⟨hq1, hq2⟩
  linarith [(abs_lt.mp h).1]

theorem step_RR {p v w : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hv : 0 < v) (hvw : v < w)
    (hw : w < 1) :
    0 < v + p * v * (1 - v) ∧ v + p * v * (1 - v) < w + p * w * (1 - w) ∧
      w + p * w * (1 - w) < 1 ∧
      RR (v + p * v * (1 - v)) (w + p * w * (1 - w)) ≤ RR v w := by
  have hA : 0 < 1 + p * (1 - v) := factor_pos hp1 hp2 (by linarith) (by linarith)
  have hB : 0 < 1 + p * (-w) := factor_pos hp1 hp2 (by linarith) (by linarith)
  have hC : 0 < 1 + p * (1 - w) := factor_pos hp1 hp2 (by linarith) (by linarith)
  have hE : 0 < 1 + p * (-v) := factor_pos hp1 hp2 (by linarith) (by linarith)
  have hS : 0 < 1 + p * (1 - v - w) := factor_pos hp1 hp2 (by linarith) (by linarith)
  have e1 : v + p * v * (1 - v) = v * (1 + p * (1 - v)) := by ring
  have e2 : 1 - (w + p * w * (1 - w)) = (1 - w) * (1 + p * (-w)) := by ring
  have e3 : w + p * w * (1 - w) = w * (1 + p * (1 - w)) := by ring
  have e4 : 1 - (v + p * v * (1 - v)) = (1 - v) * (1 + p * (-v)) := by ring
  have e5 : (w + p * w * (1 - w)) - (v + p * v * (1 - v)) = (w - v) * (1 + p * (1 - v - w)) := by
    ring
  have h1 : 0 < v + p * v * (1 - v) := by rw [e1]; exact mul_pos hv hA
  have h2 : v + p * v * (1 - v) < w + p * w * (1 - w) := by
    have := mul_pos (sub_pos.mpr hvw) hS
    rw [← e5] at this
    linarith
  have h3 : w + p * w * (1 - w) < 1 := by
    have := mul_pos (sub_pos.mpr hw) hB
    rw [← e2] at this
    linarith
  refine ⟨h1, h2, h3, ?_⟩
  unfold RR
  have hd1 : 0 < (w + p * w * (1 - w)) * (1 - (v + p * v * (1 - v))) := by
    rw [e3, e4]
    exact mul_pos (mul_pos (by linarith) hC) (mul_pos (by linarith) hE)
  have hd2 : 0 < w * (1 - v) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hd1 hd2, e2, e4, e1, e3]
  have key : (1 + p * (1 - v)) * (1 + p * (-w)) ≤ (1 + p * (1 - w)) * (1 + p * (-v)) := by
    nlinarith [mul_nonneg (sq_nonneg p) (sub_pos.mpr hvw).le]
  have hP : 0 ≤ v * (1 - w) * (w * (1 - v)) :=
    (mul_pos (mul_pos hv (by linarith)) hd2).le
  have := mul_le_mul_of_nonneg_left key hP
  linarith

theorem eval_RR (a : List (Set.Icc (-1 : ℝ) 1)) : ∀ v w : ℝ, 0 < v → v < w → w < 1 →
    0 < evalParams a v ∧ evalParams a v < evalParams a w ∧ evalParams a w < 1 ∧
      RR (evalParams a v) (evalParams a w) ≤ RR v w := by
  induction a with
  | nil =>
    intro v w hv hvw hw
    exact ⟨hv, hvw, hw, le_rfl⟩
  | cons p a ih =>
    intro v w hv hvw hw
    obtain ⟨h1, h2, h3, h4⟩ := step_RR p.2.1 p.2.2 hv hvw hw
    obtain ⟨k1, k2, k3, k4⟩ := ih _ _ h1 h2 h3
    exact ⟨k1, k2, k3, k4.trans h4⟩

theorem OMA.solution : type_of% @OMA.S_mo_150888.main := by
  intro H
  have hmono : StrictMono fun x : ℝ => ((2 * x - 1) ^ 3 + 1) / 2 := by
    intro x y hxy
    have h := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)) (show 2 * x - 1 < 2 * y - 1 by
      linarith)
    have h' : (2 * x - 1) ^ 3 < (2 * y - 1) ^ 3 := h
    show ((2 * x - 1) ^ 3 + 1) / 2 < ((2 * y - 1) ^ 3 + 1) / 2
    linarith
  obtain ⟨a, ha⟩ := H (fun x : ℝ => ((2 * x - 1) ^ 3 + 1) / 2)
    (by fun_prop) (hmono.strictMonoOn _)
    (fun x hx => by
      have h0 : ((2 * (0 : ℝ) - 1) ^ 3 + 1) / 2 ≤ ((2 * x - 1) ^ 3 + 1) / 2 := hmono.monotone hx.1
      have h1 : ((2 * x - 1) ^ 3 + 1) / 2 ≤ ((2 * (1 : ℝ) - 1) ^ 3 + 1) / 2 := hmono.monotone hx.2
      constructor
      · norm_num at h0; linarith
      · norm_num at h1; linarith)
    (by norm_num) (by norm_num) (1 / 27) (by norm_num)
  have hv := ha (1 / 3) ⟨by norm_num, by norm_num⟩
  have hw := ha (2 / 3) ⟨by norm_num, by norm_num⟩
  norm_num at hv hw
  rw [abs_lt] at hv hw
  obtain ⟨k1, k2, k3, k4⟩ := eval_RR a (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  unfold RR at k4
  norm_num at k4
  have hden : 0 < evalParams a (2 / 3) * (1 - evalParams a (1 / 3)) :=
    mul_pos (k1.trans k2) (by linarith)
  rw [div_le_iff₀ hden] at k4
  have hv' : 4 / 9 < evalParams a (1 / 3) := by linarith [hv.1]
  have hw' : evalParams a (2 / 3) < 5 / 9 := by linarith [hw.2]
  nlinarith [mul_pos (sub_pos.mpr hv') (sub_pos.mpr hw'),
    mul_pos (sub_pos.mpr hw') (show (0 : ℝ) < 1 - evalParams a (1 / 3) by linarith)]
