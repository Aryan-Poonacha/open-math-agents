import OMAStatements.S_mo_331067

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331067.main) := by
  intro hall
  let S := AddCircle (1:ℝ)
  let a : S := ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ))
  let H := AddSubgroup.zmultiples a
  let K := AddCommGroup.torsion S
  have hH : Dense (H : Set S) := by
    rw [show (H : Set S) = Set.range (fun n : ℤ => n • a) from rfl]
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have hK : Dense (K : Set S) := by
    let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
    have hq : DenseRange q := (QuotientAddGroup.mk'_surjective _).denseRange
    have hd := hq.comp Rat.isDenseEmbedding_coe_real.dense (AddCircle.continuous_mk' (1:ℝ))
    apply hd.mono
    rintro _ ⟨r,rfl⟩
    exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨r,by simp⟩
  obtain ⟨e⟩ := hall H K hH hK
  let t : S := ((1/2 : ℝ) : AddCircle (1:ℝ))
  have ht : addOrderOf t = 2 := AddCircle.addOrderOf_period_div (p := (1:ℝ)) (n := 2) (by decide)
  have hn : t ≠ 0 := by intro eq; simp [eq] at ht
  have two : (2:ℕ) • t = 0 := ht ▸ addOrderOf_nsmul_eq_zero t
  have infiniteOrder : ¬ IsOfFinAddOrder a := by
    intro h
    obtain ⟨r,hr⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp h
    exact irrational_sqrt_two ⟨r,by simpa using hr⟩
  have nz : t ∉ H := by
    rintro ⟨n,en⟩
    change n • a = t at en
    have inj : Function.Injective (fun n : ℤ => n • a) := injective_zsmul_iff_not_isOfFinAddOrder.mpr infiniteOrder
    have zeroN : (2:ℤ)*n = 0 := inj (by
      change ((2:ℤ)*n) • a = (0:ℤ) • a
      rw [mul_smul,en,zero_smul]
      simpa only [two_zsmul,two_nsmul] using two)
    have : n = 0 := by omega
    simp [this] at en
    exact hn en.symm
  let m := QuotientAddGroup.mk' H
  have hz : (2:ℕ) • e (m t) = 0 := by rw [← map_nsmul,← map_nsmul,two,map_zero,map_zero]
  have ht0 : e (m t) = 0 := (nsmul_eq_zero_iff_right (by decide : (2:ℕ) ≠ 0)).mp hz
  apply nz
  exact (QuotientAddGroup.eq_zero_iff t).mp (e.injective (ht0.trans (map_zero e).symm))
