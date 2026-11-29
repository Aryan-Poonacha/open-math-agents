import OMAStatements.S_mo_6429

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro H
  obtain ⟨A, hA⟩ := H (fun z => z) 2
  have h00 := hA 0 0
  have h11 := hA 1 1
  simp [Matrix.adjugate_fin_two] at h00 h11
  have h : ((1 : ℂ) + 1) * (1 + 1) = 1 := by rw [← h11, ← h00]; ring
  norm_num at h
