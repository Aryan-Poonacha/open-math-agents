import OMAStatements.S_mo_375620

open OMA.S_mo_375620 MvPowerSeries MvPowerSeries.WithPiTopology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375620.main) := by
  classical
  rintro ⟨inner,_,hin,_⟩
  let m := Finsupp.single (0:ℕ) (1:ℕ)
  let g := fun J => coeff m (term 1 J)
  have hs : Summable g := ((hasSum_iff_hasSum_coeff.mp (hin 1)) m).summable
  have finite : (Function.support g).Finite := hs.hasFiniteSupport_of_discreteTopology
  let pair (n : ℕ) : {J : Finset ℕ // J.card = 1+1} :=
    ⟨{0,n+1},by simp⟩
  have inj : Function.Injective pair := by
    intro a b hab
    have mem : a+1 ∈ (pair b).val := hab ▸ (show a+1 ∈ (pair a).val by simp [pair])
    simpa [pair] using mem
  apply Set.infinite_range_of_injective inj
  apply finite.subset
  rintro _ ⟨n,rfl⟩
  change coeff m (term 1 (pair n)) ≠ 0
  simp [term,pair,m,Finset.sum_insert,coeff_index_single_X]
