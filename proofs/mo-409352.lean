import OMAStatements.S_mo_409352

open OMA.S_mo_409352 in
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨1, {x | x 0 ≠ 0}, ?_, ?_⟩
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · rintro ⟨r, hr, h1, -⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ erode r (inflate r {x | x 0 ≠ 0}) := by
      intro y hy
      unfold inflate
      rw [Set.mem_iUnion₂]
      by_cases hy0 : y 0 = 0
      · refine ⟨EuclideanSpace.single 0 r, ?_, ?_⟩
        · show (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0
          simp [hr.ne']
        · have hyz : y = 0 := by
            ext i
            rw [Subsingleton.elim i 0]
            exact hy0
          rw [hyz, Metric.mem_closedBall, dist_comm, dist_zero_right]
          simp [abs_of_pos hr]
      · exact ⟨y, hy0, Metric.mem_closedBall_self hr.le⟩
    rw [h1] at h0
    exact h0 rfl
