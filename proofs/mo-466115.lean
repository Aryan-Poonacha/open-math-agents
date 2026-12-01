import OMAStatements.S_mo_466115

open OMA.S_mo_466115

private def relabelFn (a : Fin 5) : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (a*i))

private def relabel : Position where
  toFun := relabelFn 3
  invFun := relabelFn 2
  left_inv := by decide
  right_inv := by decide

private def axes : Equiv.Perm Face := relabel.trans
  { toFun := fun x => (!x.1, x.2)
    invFun := fun x => (!x.1, x.2)
    left_inv := by decide
    right_inv := by decide }

private def conjugate : MulAut Position := MulAut.conj relabel

set_option maxHeartbeats 2000000 in
private theorem turnSquare : ∀ c : Face, ∀ x : Face,
    relabel ((turn c) x) = (turn (axes c) ^ 2) (relabel x) := by decide

private theorem moveMatch (cw : Bool) (c : Face) :
    conjugate (move 1 cw c) = move 2 cw (axes c) := by
  have h : conjugate (turn c) = (turn (axes c)) ^ 2 := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := relabel.surjective x
    simpa [conjugate, MulAut.conj_apply, Equiv.Perm.mul_apply] using turnSquare c y
  cases cw <;> simp [move, h]

private theorem followMatch (xs : List Position) (p : Position) (cw : Bool) :
    follows 1 p cw xs ↔ follows 2 (conjugate p) cw (xs.map conjugate) := by
  induction xs generalizing p cw with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, follows, ← ih]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨axes c, by rw [map_mul, moveMatch]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨d, rfl⟩ := axes.surjective c
      exact ⟨d, conjugate.injective (by rw [map_mul, moveMatch, hc])⟩

private theorem historyMatch (xs : List Position) :
    history 1 xs ↔ history 2 (xs.map conjugate) :=
  exists_congr fun cw => by simpa using followMatch xs 1 cw

private theorem reachableMatch (p : Position) : reachable 1 p ↔ reachable 2 (conjugate p) := by
  constructor
  · rintro (rfl | ⟨xs, hx⟩)
    · exact Or.inl (map_one conjugate)
    · exact Or.inr ⟨xs.map conjugate, by simpa using (historyMatch _).mp hx⟩
  · rintro (hp | ⟨xs, hx⟩)
    · exact Or.inl (conjugate.injective (hp.trans (map_one conjugate).symm))
    · refine Or.inr ⟨xs.map conjugate.symm, (historyMatch _).mpr ?_⟩
      simpa [List.map_map, Function.comp_def] using hx

theorem OMA.solution : type_of% @OMA.S_mo_466115.main := by
  let e := conjugate.toEquiv.subtypeEquiv reachableMatch
  refine ⟨e, Subtype.ext (map_one conjugate), fun xs => ?_⟩
  change history 1 (xs.map Subtype.val) ↔ history 2 (xs.map (fun p => conjugate p.val))
  exact (historyMatch (xs.map Subtype.val)).trans (by rw [List.map_map]; rfl)
