import OMAStatements.S_mo_159897

open OMA.S_mo_159897 Set Filter
open scoped Topology

namespace EntropySegment
abbrev V := Fin 2 → ℝ
def seg : Set V := {x | 1/4 ≤ x 0 ∧ x 0 ≤ 3/4 ∧ x 0 + x 1 = 1}
noncomputable def p : V := fun _ => 1/2
noncomputable def a : V := ![1/4, 3/4]
noncomputable def c (k : ℕ) : V := ![Real.log (1/2) + 1/((k : ℝ)+1), Real.log (1/2)]

lemma closed_seg : IsClosed seg := by
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

lemma convex_seg : Convex ℝ seg := by
  intro x hx y hy s t hs ht hst
  rcases hx with ⟨hx1,hx2,hx3⟩
  rcases hy with ⟨hy1,hy2,hy3⟩
  change 1/4 ≤ s * x 0 + t * y 0 ∧ s * x 0 + t * y 0 ≤ 3/4 ∧
    s * x 0 + t * y 0 + (s * x 1 + t * y 1) = 1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hx1), mul_nonneg ht (sub_nonneg.mpr hy1)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hx2), mul_nonneg ht (sub_nonneg.mpr hy2)]
  · linear_combination s * hx3 + t * hy3 + hst

lemma tangent {x : ℝ} (hx : 0 < x) (hne : x ≠ 1/2) :
    x * (Real.log (1/2) - Real.log x) < 1/2 - x := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1/2 : ℝ)/x by positivity)
    (show (1/2 : ℝ)/x ≠ 1 by intro eq; apply hne; linarith [(div_eq_iff hx.ne').mp eq])
  rw [Real.log_div (by norm_num) hx.ne'] at h
  have hx' := mul_lt_mul_of_pos_right h hx
  calc
    _ = (Real.log (1/2) - Real.log x) * x := mul_comm _ _
    _ < ((1/2)/x - 1) * x := hx'
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul]

lemma entropy_max (x : V) (hx : x ∈ seg) (hne : x ≠ p) : entropy x < entropy p := by
  rcases hx with ⟨hx1, hx2, hx3⟩
  have hp0 : x 0 ≠ 1/2 := by
    intro ht
    apply hne
    funext i
    fin_cases i <;> dsimp [p] <;> linarith
  have hp1 : x 1 ≠ 1/2 := by intro ht; exact hp0 (by linarith)
  have h0 := tangent (x := x 0) (by linarith) hp0
  have h1 := tangent (x := x 1) (by linarith) hp1
  simp only [entropy, Fin.sum_univ_two, p]
  rw [show x 1 = 1 - x 0 by linarith] at h1 ⊢
  linarith only [h0, h1]

lemma score_seg (k : ℕ) (x : V) (hx : x ∈ seg) :
    score x (c k) = - Real.log (1/2) - x 0 / (k+1 : ℝ) := by
  have h := hx.2.2
  simp [score, c, Fin.sum_univ_two, show x 1 = 1 - x 0 by linarith]
  ring

end EntropySegment

open EntropySegment

theorem OMA.solution : type_of% @OMA.S_mo_159897.main := by
  classical
  intro h
  have hp : p ∈ seg := by norm_num [p,seg]
  have ha : a ∈ seg := by norm_num [a,seg]
  obtain ⟨q,hq,ht⟩ := h 2 seg p c closed_seg convex_seg (by
    intro x hx
    rcases hx with ⟨h1,h2,h3⟩
    refine ⟨fun i => ?_, by simpa [Fin.sum_univ_two] using h3⟩
    fin_cases i <;> dsimp <;> linarith) hp (by intro i; norm_num [p]) entropy_max (by
      intro i
      fin_cases i
      · simpa [c,p] using (tendsto_const_nhds (x := Real.log (1/2 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simpa [c,p] using (tendsto_const_nhds (x := Real.log (1/2 : ℝ)) (f := atTop (α := ℕ))))
  have he (k : ℕ) : q k 0 = 1/4 := by
    have hi := (hq k).2 a ha
    rw [score_seg k a ha, score_seg k (q k) (hq k).1] at hi
    have hle : (q k 0)/(k+1 : ℝ) ≤ (a 0)/(k+1 : ℝ) := by linarith
    have hle' := (div_le_div_iff_of_pos_right (by positivity : 0 < (k+1 : ℝ))).mp hle
    exact le_antisymm hle' (hq k).1.1
  have hlim := tendsto_pi_nhds.mp ht 0
  simp only [he, p] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at this
