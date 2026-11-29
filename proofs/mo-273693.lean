import OMAStatements.S_mo_273693
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  classical
  intro h
  let t : PowerSeries ℚ := PowerSeries.X
  let f := HahnSeries.ofPowerSeries ℤ ℚ
  have ht : f t ≠ 0 := by
    intro he
    have := HahnSeries.ofPowerSeries_injective (he.trans (map_zero f).symm)
    exact PowerSeries.X_ne_zero this
  let φ : MvPolynomial (Fin 1) (PowerSeries ℚ) →+* LaurentSeries ℚ :=
    MvPolynomial.eval₂Hom f (fun _ => (f t)⁻¹)
  let u : MvPolynomial (Fin 1) (PowerSeries ℚ) := MvPolynomial.C t * MvPolynomial.X 0 - 1
  have hu : u ∈ RingHom.ker φ := by
    change φ u = 0
    simp [u, φ, ht]
  obtain ⟨N, _, hirr⟩ := h ℚ 1 _ (RingHom.ker_isPrime φ)
  obtain ⟨p, hp, htN⟩ := hirr.nonempty
  have htP := p.isPrime.mem_of_pow_mem N htN
  have hm := p.asIdeal.mul_mem_right (MvPolynomial.X (0 : Fin 1)) htP
  have huP := hp hu
  have ho : (1 : MvPolynomial (Fin 1) (PowerSeries ℚ)) ∈ p.asIdeal := by
    simpa [u, t] using p.asIdeal.sub_mem hm huP
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ho isUnit_one)
