import OMAStatements.S_mo_77167

/-!
Disproof for mo-77167. With a_0 = a_1 = b_1 = 0, a_2 = 1 and b_2 = i the polynomial is
p(t) = cos(2t) + i sin(2t), and p(t) = p(t + pi). So every pair (t, t + pi) with 0 < t < pi is a
self-intersection, and there are infinitely many of them.
-/

open OMA.S_mo_77167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77167.main) := by
  intro h
  have hhyp : ¬ ∃ (z : ℂ) (r s : ℝ), (1 : ℂ) = (r : ℂ) * z ∧ Complex.I = (s : ℂ) * z := by
    rintro ⟨z, r, s, h1, h2⟩
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    have e3 := congrArg Complex.im h2
    simp at e1 e2 e3
    rcases e2 with hr | hz
    · rw [hr] at e1
      simp at e1
    · rw [hz] at e3
      simp at e3
  have hfin := h 0 0 0 1 Complex.I hhyp
  have himg := hfin.image Prod.fst
  refine Set.Ioo_infinite Real.pi_pos (himg.subset fun t ht => ?_)
  have hpi := Real.pi_pos
  refine ⟨(t, t + Real.pi), ⟨⟨ht.1.le, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ?_, by simp [hpi.ne']⟩, rfl⟩
  show trigPoly 0 0 0 1 Complex.I t = trigPoly 0 0 0 1 Complex.I (t + Real.pi)
  unfold trigPoly
  rw [show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]
  simp
