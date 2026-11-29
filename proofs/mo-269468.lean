import OMAStatements.S_mo_269468

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_269468.main := by
  intro p hp h
  let S := Spec (CommRingCat.of (LaurentSeries (ZMod p)))
  let X : Over S := Over.mk (𝟙 S)
  obtain ⟨n, _, hn⟩ := h X
  obtain ⟨a, _, ha⟩ := hn 0
  let F := Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))
  have t : IsTerminal X := Over.mkIdTerminal
  exact ha ⟨(IsTerminal.isTerminalObj F X t).uniqueUpToIso t⟩
