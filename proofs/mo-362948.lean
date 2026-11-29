import OMAStatements.S_mo_362948

open OMA.S_mo_362948 Matrix

namespace PluckerExample

def signs : Fin 6 → ℝ := ![1,1,1,-1,-1,-1]

lemma invol : diagonal signs * diagonal signs = 1 := by
  rw [diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num [signs]

def reverseSign : GL6 := ⟨diagonal signs,diagonal signs,invol,invol⟩

lemma negate_form (v : Fin 6 → ℝ) : q (reverseSign.val *ᵥ v) = -q v := by
  simp [reverseSign,q,mulVec_diagonal,signs]
  <;> ring

def witness : Fin 6 → ℝ := ![1,0,0,0,0,1]

end PluckerExample

open PluckerExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362948.main) := by
  intro eq
  have hm : ProjGenLinGroup.mk reverseSign ∈ ProjGenLinGroup.mk '' preserves :=
    ⟨reverseSign,fun v => by rw [negate_form,neg_eq_zero],rfl⟩
  rw [eq] at hm
  obtain ⟨A,hA,he⟩ := hm
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have hh := negate_form witness
  rw [← hu,Units.val_mul,← Matrix.mulVec_mulVec,hA] at hh
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal,
    q,witness] at hh
  nlinarith [sq_nonneg u.val]

