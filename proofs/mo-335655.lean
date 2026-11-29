import OMAStatements.S_mo_335655

open OMA.S_mo_335655

namespace OMA.Mo335655

theorem low (w : ℤ) (i : ℤ) (j : ℕ) (h : i-j<w) :
    below 1 (Finsupp.single (i,j) 1) w := by
  intro k l hk
  by_cases e : (i,j)=(k,l)
  · cases Prod.mk.inj e
    simp_all
  · exact False.elim (hk (Finsupp.single_eq_of_ne (Ne.symm e)))

theorem evaluate :
    jac 1 (Finsupp.single (0,1) 1 + Finsupp.single (-2,0) 1)
      (Finsupp.single (1,0) 1 + Finsupp.single (0,0) 1) = Finsupp.single (0,0) (-1) := by
  unfold jac
  rw [Finsupp.sum_add_index]
  · norm_num [Finsupp.sum_add_index,Finsupp.sum_single_index,Finsupp.single_add,
      add_mul,mul_add,Finset.sum_add_distrib]
    ext a
    by_cases h : (0,0) = a <;> simp [Finsupp.single_apply,Finsupp.mul_apply,h]
  · intros; simp
  · intros; simp [mul_add,add_mul,Finsupp.single_add, Finsupp.sum_add]

end OMA.Mo335655

open OMA.Mo335655

theorem OMA.solution : type_of% @OMA.S_mo_335655.main := by
  intro h
  have he := h 1 (-1) 1 1 (Finsupp.single (-2,0) 1) (Finsupp.single (0,0) 1)
    (by decide) (by decide) one_ne_zero one_ne_zero (low _ _ _ (by norm_num))
    (low _ _ _ (by norm_num)) ⟨-1,by norm_num,by simpa using evaluate⟩
  have h0 := congrArg (fun v : Expansion => v (0,0)) he.2
  simpa using h0
