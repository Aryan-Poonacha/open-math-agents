import OMAStatements.S_mo_256450

open OMA.S_mo_256450 in
theorem OMA.solution : type_of% @OMA.S_mo_256450.main := by
  intro h
  let a (n : ℤ) : ℝ := (n % 2 : ℤ)
  have two : shift (shift a) = a := by
    funext n
    dsimp [shift, a]
    exact_mod_cast (show (n + 1 + 1) % 2 = n % 2 by omega)
  have distinct : a ≠ shift a := by
    intro ha
    have he := congrFun ha 0
    norm_num [a, shift] at he
  let B : Set (ℤ → ℝ) := {a, shift a}
  have closed : IsClosed B := (Set.finite_singleton (shift a)).insert a |>.isClosed
  have stable : B = shift '' B := by
    rw [show B = {a, shift a} from rfl, Set.image_pair, two, Set.pair_comm]
  obtain ⟨f, _, hf, equiv⟩ := h Unit (fun _ => B)
    (fun _ => ⟨a, Set.mem_insert _ _⟩) (fun _ => closed) (fun O _ => by
      by_cases hO : (B ∩ O).Nonempty <;> simp [hO]) (fun _ => stable)
  let x : ℤ → Unit := fun _ => ()
  have fixed : f x = shift (f x) := congrFun equiv x
  rcases Set.mem_insert_iff.mp (hf x) with ha | hb
  · rw [ha] at fixed
    exact distinct fixed
  · have hb' : f x = shift a := hb
    rw [hb', two] at fixed
    exact distinct fixed.symm
