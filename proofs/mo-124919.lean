import OMAStatements.S_mo_124919

open EuclideanGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C h
  have hCAB : ¬ Collinear ℝ ({C, A, B} : Set V) := by
    rwa [show ({C, A, B} : Set V) = {A, B, C} by ext x; simp; tauto]
  have hBAC : ¬ Collinear ℝ ({B, A, C} : Set V) := by
    rwa [show ({B, A, C} : Set V) = {A, B, C} by ext x; simp; tauto]
  have hCBA : ¬ Collinear ℝ ({C, B, A} : Set V) := by
    rwa [show ({C, B, A} : Set V) = {A, B, C} by ext x; simp; tauto]
  have hBCA : ¬ Collinear ℝ ({B, C, A} : Set V) := by
    rwa [show ({B, C, A} : Set V) = {A, B, C} by ext x; simp; tauto]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [dist_comm A C, dist_comm B C]
      refine (angle_le_iff_dist_le hCAB).mp ?_
      rw [angle_comm C B A, angle_comm C A B]
      exact h1
    · rw [dist_comm A B]
      refine (angle_le_iff_dist_le hBAC).mp ?_
      rw [angle_comm B C A]
      exact h2
  · rintro ⟨h1, h2⟩
    constructor
    · rw [dist_comm B C, dist_comm A C]
      refine (angle_le_iff_dist_le hCBA).mp ?_
      rw [angle_comm C A B, angle_comm C B A]
      exact h1
    · rw [dist_comm A B]
      refine (angle_le_iff_dist_le hBCA).mp ?_
      rw [angle_comm B C A]
      exact h2
