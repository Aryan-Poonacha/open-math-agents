import OMAStatements.S_mo_448921

open OMA.S_mo_448921

theorem OMA.solution : type_of% @OMA.S_mo_448921.main := by
  intro H
  obtain ⟨m, hm, -⟩ := H Unit Bool Bool Bool Bool
    (fun W x => x (fun p => x (fun q => q.2 (p.1, ())))) (fun U V f x => rfl)
  have hx := hm Bool (fun k => k (false, fun _ => false) || k (true, fun z => !z.1))
  have hy := hm Bool (fun k => k (false, fun _ => false))
  have e : evalLeg Unit Bool Bool Bool Bool
      (fun k => k (false, fun _ => false) || k (true, fun z => !z.1))
      = evalLeg Unit Bool Bool Bool Bool (fun k => k (false, fun _ => false)) := by
    funext k
    simp [evalLeg]
  rw [e, hy] at hx
  simp at hx
