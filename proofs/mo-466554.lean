import OMAStatements.S_mo_466554

namespace OMA.MO466554

open Matrix
variable {K G I : Type*} [Field K] [Group G] [Fintype G]
  [Fintype I] [DecidableEq I]

omit [Fintype G] in
private theorem scalar_of_irreducible [IsAlgClosed K] [Nonempty I]
    (U : G →* Matrix I I K)
    (hirr : ∀ W : Submodule K (I → K),
      (∀ (g : G) (v : I → K), v ∈ W → (U g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : Matrix I I K) (hc : ∀ g, S * U g = U g * S) :
    ∃ a : K, S = a • (1 : Matrix I I K) := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue S.mulVecLin
  have htop := (hirr (Module.End.eigenspace S.mulVecLin a) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change S.mulVec v = a • v at hv
    change S.mulVec ((U g).mulVec v) = a • (U g).mulVec v
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])).resolve_left ha
  refine ⟨a, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v ∈ Module.End.eigenspace S.mulVecLin a := htop.symm ▸ Submodule.mem_top
  simpa [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
    (Module.End.mem_eigenspace_iff.mp hv)

private theorem averaged [IsAlgClosed K] [Nonempty I] (U : G →* Matrix I I K)
    (hirr : ∀ W : Submodule K (I → K),
      (∀ (g : G) (v : I → K), v ∈ W → (U g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (B : Matrix I I K) :
    (Fintype.card I : K) • (∑ g : G, U g⁻¹ * B * U g) =
      ((Fintype.card G : K) * B.trace) • (1 : Matrix I I K) := by
  let S := ∑ g : G, U g⁻¹ * B * U g
  have hc (h : G) : S * U h = U h * S := by
    have reidx := Equiv.sum_comp (Equiv.mulRight h) (fun g : G => U g⁻¹ * B * U g)
    change (∑ g : G, U g⁻¹ * B * U g) * U h = U h * (∑ g : G, U g⁻¹ * B * U g)
    conv_rhs => rw [← reidx]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    change U g⁻¹ * B * U g * U h = U h * (U (g * h)⁻¹ * B * U (g * h))
    simp only [_root_.mul_inv_rev, map_mul]
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, one_mul]
    rw [map_mul, mul_assoc (U g⁻¹ * B)]
  obtain ⟨a, ha⟩ := scalar_of_irreducible U hirr S hc
  have ht (g : G) : (U g⁻¹ * B * U g).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have htS : S.trace = (Fintype.card G : K) * B.trace := by
    simp [S, Matrix.trace_sum, ht, nsmul_eq_mul]
  change (Fintype.card I : K) • S = _
  rw [ha, smul_smul]
  rw [ha, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm] at htS
  rw [htS]
private theorem entry_average [IsAlgClosed K] [Nonempty I] (U : G →* Matrix I I K)
    (hirr : ∀ W : Submodule K (I → K),
      (∀ (g : G) (v : I → K), v ∈ W → (U g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (u v i j : I) :
    (Fintype.card I : K) * (∑ g : G, U g⁻¹ u v * U g j i) =
      if u = i ∧ v = j then (Fintype.card G : K) else 0 := by
  have hs (L R : Matrix I I K) :
      (L * Matrix.single v j (1 : K) * R : Matrix I I K) u i = L u v * R j i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.mul_single_apply_same]
    · intro t _ ht
      simp [Matrix.mul_single_apply_of_ne (1 : K) v j u t ht L]
    · simp
  have h := congrArg (fun M : Matrix I I K => M u i)
    (averaged U hirr (Matrix.single v j 1))
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hs, Matrix.one_apply] at h
  by_cases hv : v = j
  · subst j
    simpa [Matrix.trace_single_eq_same, mul_ite] using h
  · simpa [hv, Matrix.trace_single_eq_of_ne _ _ _ hv] using h

private theorem trace_detects [IsAlgClosed K] [Nonempty I] (U : G →* Matrix I I K)
    (hirr : ∀ W : Submodule K (I → K),
      (∀ (g : G) (v : I → K), v ∈ W → (U g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcard : (Fintype.card G : K) ≠ 0) (X : Matrix I I K)
    (hz : ∀ g, (X * U g).trace = 0) : X = 0 := by
  ext u v
  change X u v = 0
  have hx : (∑ g : G, (X * U g).trace * U g⁻¹ u v) =
      ∑ i : I, ∑ j : I, X i j * ∑ g : G, U g⁻¹ u v * U g j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro g _
    ring
  have h := congrArg (fun t : K => (Fintype.card I : K) * t) hx
  simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero, Finset.mul_sum] at h
  have he (i j : I) : (∑ g : G, (Fintype.card I : K) *
      (X i j * (U g⁻¹ u v * U g j i))) =
      X i j * (if u = i ∧ v = j then (Fintype.card G : K) else 0) := by
    rw [← entry_average U hirr u v i j, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  simp only [he] at h
  simp [mul_ite, ite_and] at h
  exact h.resolve_right hcard
end OMA.MO466554

theorem OMA.solution : type_of% @OMA.S_mo_466554.main := by
  classical
  intro k _ _ p n hp _ hn H hcop hirr
  dsimp only
  intro A htr hstable hA _
  by_contra hfree
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  have hz (g : H) : (x * g.val.val).trace = 0 := by
    by_cases hg : g = 1
    · subst g
      simpa using htr x hx
    let T : A →ₗ[k] A := {
      toFun := fun y => ⟨g.val.val * y.val * (g.val⁻¹).val - y.val,
        A.sub_mem (hstable g y.val y.property) y.property⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        change _ * (y.val + z.val) * _ - (y.val + z.val) = _ + _
        simp only [mul_add, add_mul]
        abel
      map_smul' := by
        intro r y
        apply Subtype.ext
        change _ * (r • y.val) * _ - r • y.val = r • _
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
    have hker : T.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      by_contra hy0
      apply hfree
      refine ⟨y.val, y.property, ?_, g, hg, ?_⟩
      · exact fun hz => hy0 (Subtype.ext hz)
      · exact sub_eq_zero.mp (congrArg Subtype.val hy)
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective
      (LinearMap.ker_eq_bot.mp hker) (⟨x, hx⟩ : A)
    have hy' : g.val.val * y.val * (g.val⁻¹).val - y.val = x := congrArg Subtype.val hy
    rw [← hy', sub_mul, Matrix.trace_sub, mul_assoc (g.val.val * y.val),
      Units.inv_mul, mul_one, Matrix.trace_mul_comm]
    exact sub_self _
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Fintype H := Fintype.ofFinite H
  let f := algebraMap k (AlgebraicClosure k)
  let U : H →* Matrix (Fin n) (Fin n) (AlgebraicClosure k) :=
    f.mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp H.subtype)
  have hcardk : (Fintype.card H : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p, ← Nat.card_eq_fintype_card]
    exact hp.out.coprime_iff_not_dvd.mp hcop.symm
  have hcard : (Fintype.card H : AlgebraicClosure k) ≠ 0 := by
    intro hc
    apply hcardk
    apply f.injective
    simpa only [map_natCast, map_zero] using hc
  have hzero := OMA.MO466554.trace_detects U hirr hcard (x.map f) (by
    intro g
    change (x.map f * g.val.val.map f).trace = 0
    rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, hz, map_zero])
  apply hx0
  ext i j
  apply f.injective
  simpa [Matrix.map_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) (AlgebraicClosure k) => M i j) hzero
