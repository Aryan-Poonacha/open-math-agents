import OMAStatements.S_mo_344252

open OMA.S_mo_344252 Matrix

private theorem triangular_lift (m : ℕ+) (B : SL (ZMod (m : ℕ))) (hc : B.1 1 0 = 0) :
    ∃ A : SL ℤ, reduce m A = B := by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective (B.1 0 0)
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective (B.1 0 1)
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (B.1 1 1)
  have hdet : B.1 0 0 * B.1 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using B.2
  -- The error k vanishes modulo m. The corrected integer matrix has determinant one.
  let k := 1 - x * z
  let e := x * (1 + k)
  let t := z * y
  let A : SL ℤ := ⟨!![e, e*t-k; k, k*t+z], by
    simp [Matrix.det_fin_two_of, k, e, t]
    ring⟩
  have hk : (k : ZMod (m : ℕ)) = 0 := by simp [k, hx, hz, hdet]
  have he : (e : ZMod (m : ℕ)) = B.1 0 0 := by simp [e, hx, hk]
  have ht : (t : ZMod (m : ℕ)) = B.1 1 1 * B.1 0 1 := by simp [t, hz, hy]
  refine ⟨A, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  change ((A.1 i j : ℤ) : ZMod (m : ℕ)) = _
  fin_cases i <;> fin_cases j <;> simp [A, he, ht, hk, hz, hc, ← mul_assoc, hdet]

private theorem reduction_onto (m : ℕ+) : Function.Surjective (reduce m) := by
  intro B
  let a := (B.1 0 0).val
  let c := (B.1 1 0).val
  let g := a.gcd c
  obtain ⟨u, v, huv, ha, hc⟩ := Nat.exists_coprime a c
  obtain ⟨p, q, hpq⟩ := huv.isCoprime
  -- Bézout row operations make the lower left entry zero.
  let P : SL ℤ := ⟨!![p, q; -(v : ℤ), (u : ℤ)], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have ha' : B.1 0 0 = (u : ZMod (m : ℕ)) * (g : ℕ) := by
    simpa [a, g, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod (m : ℕ))) ha
  have hc' : B.1 1 0 = (v : ZMod (m : ℕ)) * (g : ℕ) := by
    simpa [c, g, Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod (m : ℕ))) hc
  have hzero : ((reduce m P * B).1) 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (((P.1 1 0 : ℤ) : ZMod (m : ℕ)) * B.1 0 0 +
      ((P.1 1 1 : ℤ) : ZMod (m : ℕ)) * B.1 1 0) = 0
    simp [P, ha', hc']
    ring
  obtain ⟨C, hC⟩ := triangular_lift m _ hzero
  exact ⟨P⁻¹ * C, by rw [map_mul, map_inv, hC, inv_mul_cancel_left]⟩

theorem OMA.solution : type_of% @OMA.S_mo_344252.main := by
  constructor
  · exact fun _ => reduction_onto
  intro h B
  apply mem_closure_iff.mpr
  intro U hU hBU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, sets, hsets, hsub⟩ := isOpen_pi_iff.mp hV B.1 hBU
  -- One common modulus controls the finitely many prescribed coordinates.
  let M : ℕ+ := ∏ n ∈ I, n
  obtain ⟨A, hA⟩ := h M (B.1 M)
  refine ⟨embed A, hsub ?_, A, rfl⟩
  intro n hn
  have hd : n ∣ M := Finset.dvd_prod_of_mem (fun n : ℕ+ => n) hn
  obtain ⟨k, hk⟩ := hd
  have hd' : (n : ℕ) ∣ (M : ℕ) := ⟨(k : ℕ), congrArg (fun x : ℕ+ => (x : ℕ)) hk⟩
  have heq : (embed A).1 n = B.1 n := by
    apply Subtype.ext
    ext i j
    rw [← (embed A).2 n M hd' i j, ← B.2 n M hd' i j]
    change (ZMod.castHom hd' _) ((reduce M A).1 i j) = _
    rw [hA]
  exact heq.symm ▸ (hsets n hn).2
