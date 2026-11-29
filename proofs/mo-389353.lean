import OMAStatements.S_mo_389353

/-!
Proof for mo-389353. With a = V(f(x)), b = V(x) and delta as in the question: a is not a value of
V on fixed points, and a < b. Along a pseudoorbit starting at x, V(y_1) < a + delta, and if
V(y_i) < a + delta <= a + delta_a then V(f(y_i)) < a, so V(y_(i+1)) < a + delta. Hence
V(y_(n+1)) < a + delta <= (a + b)/2 < b = V(x), so y_(n+1) is not x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V _ hdec _ z _ N htail r hr ε _ hcont
  rintro ⟨n, y, hy0, hyn, hstep⟩
  obtain ⟨x, hx⟩ : ∃ x : X, x = f^[N] z := ⟨_, rfl⟩
  rw [← hx] at hy0 hyn hcont htail
  have hfx : f x ≠ x := by
    intro h
    exact htail N le_rfl (V x) ⟨x, h, rfl⟩ (by rw [← hx]; exact Set.left_mem_uIcc)
  have hab : V (f x) < V x := hdec x hfx
  have haF : V (f x) ∉ V '' {p : X | f p = p} := by
    intro h
    refine htail (N + 1) (Nat.le_succ N) _ h ?_
    rw [Function.iterate_succ_apply', ← hx]
    exact Set.right_mem_uIcc
  obtain ⟨-, hra⟩ := hr _ haF
  have hδa : min (min (r (V (f x))) (r (V x))) ((V x - V (f x)) / 2) ≤ r (V (f x)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδh : min (min (r (V (f x))) (r (V x))) ((V x - V (f x)) / 2) ≤ (V x - V (f x)) / 2 :=
    min_le_right _ _
  have hind : ∀ i : ℕ, i ≤ n → V (y (i + 1)) <
      V (f x) + min (min (r (V (f x))) (r (V x))) ((V x - V (f x)) / 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := hcont _ _ (hstep 0 (Nat.zero_le n))
      rw [hy0] at h1
      linarith [(abs_lt.mp h1).1]
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 : V (f (y (i + 1))) < V (f x) := hra _ (by linarith)
      have h3 := hcont _ _ (hstep (i + 1) hi)
      linarith [(abs_lt.mp h3).1]
  have hfin := hind n le_rfl
  rw [hyn] at hfin
  linarith
