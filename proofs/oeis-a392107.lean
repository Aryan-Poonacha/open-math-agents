import OMAStatements.S_oeis_a392107

open OMA.S_oeis_a392107

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392107.main) := by
  intro h
  obtain ⟨n, _, hn⟩ := (h 2 (by decide)).nonempty
  obtain ⟨_, hword, hm⟩ := hn.1
  let i : Fin (word n).length := ⟨0, List.length_pos_iff.mpr hword⟩
  have hzero : (word n).get i = 0 := by
    simpa [i, Nat.nth_prime_one_eq_three] using hm i
  have hmem := List.get_mem (word n) i
  rw [hzero] at hmem
  unfold word at hmem
  obtain ⟨d, _, hd⟩ := List.mem_map.mp hmem
  exact (Nat.succ_ne_zero d) hd
