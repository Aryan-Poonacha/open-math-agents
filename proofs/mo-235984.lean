import OMAStatements.S_mo_235984

open OMA.S_mo_235984 Set

private noncomputable def curve (n N : ℕ) : Circle →* (Fin n → Circle) :=
  MonoidHom.pi fun i => zpowGroupHom ((N : ℤ)^i.val)

private theorem curve_cont (n N : ℕ) : Continuous (curve n N) := by
  apply continuous_pi
  intro i
  exact continuous_id.zpow _

private theorem combine {ι : Type*} (s : Finset ι) (f : ι → ℤ) (z : Circle) :
    (∏ i ∈ s, z^(f i)) = z^(∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi h => simp [hi,h,zpow_add]

private theorem roots (m : ℤ) (hm : m ≠ 0) (z : Circle) : ∃ y : Circle, y^m=z := by
  obtain ⟨x,rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (x/(m:ℝ)),?_⟩
  rw [← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1
  field_simp

private theorem finite_bad {n : ℕ} (H : Subgroup (Fin n → Circle)) (hp : H ≠ ⊤) :
    {N : ℕ | (curve n N).range ≤ H}.Finite := by
  classical
  by_contra hf
  let S := {N : ℕ | (curve n N).range ≤ H}
  let e := Set.Infinite.natEmbedding S hf
  let N (i : Fin n) : ℕ := (e i.val).val
  let V := Matrix.vandermonde (fun i : Fin n => (N i : ℤ))
  have hd : V.det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j h
    apply Fin.ext
    apply e.injective
    apply Subtype.ext
    change (N i : ℤ) = (N j : ℤ) at h
    change N i = N j
    exact_mod_cast h
  have hrow (j i : Fin n) : ∑ k, V.adjugate j k * V k i = V.det * (if j=i then 1 else 0) := by
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j i) (Matrix.adjugate_mul V)
  apply hp
  apply top_unique
  intro t _
  rw [← Finset.univ_prod_mulSingle t]
  apply H.prod_mem
  intro j _
  obtain ⟨z,hz⟩ := roots V.det hd (t j)
  have heq : (∏ k, curve n (N k) (z ^ V.adjugate j k)) = Pi.mulSingle j (t j) := by
    funext i
    rw [Finset.prod_apply,Pi.mulSingle_apply]
    change (∏ k, (z ^ V.adjugate j k)^(V k i)) = _
    simp only [← zpow_mul,combine,hrow]
    by_cases h : i=j <;> simp [h,Ne.symm,hz]
  rw [← heq]
  apply H.prod_mem
  intro k _
  exact (show (curve n (N k)).range ≤ H from (e k.val).property) ⟨_,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_235984.main := by
  intro n hn X tx act ca hX
  classical
  let T := Fin n → Circle
  let H (x : X) := MulAction.stabilizer T x
  let K (x : X) := connectedComponentIn (H x : Set T) (1:T)
  let B (s : Set T) := {N : ℕ | (curve n N).range.carrier ⊆ s ∧
    ∃ x, K x = s ∧ H x ≠ ⊤}
  have hf (s : Set T) : (B s).Finite := by
    by_cases h : ∃ x, K x = s ∧ H x ≠ ⊤
    · obtain ⟨x,rfl,hp⟩ := h
      apply (finite_bad (H x) hp).subset
      intro N hN
      exact hN.1.trans (connectedComponentIn_subset _ _)
    · simpa [B,h] using (finite_empty : (∅ : Set ℕ).Finite)
  obtain ⟨N,hN⟩ := ((show (range K).Finite from hX).biUnion (fun s _ => hf s)).exists_notMem
  let L := (curve n N).range
  refine ⟨L, ⟨curve n N,curve_cont _ _,?_,rfl⟩,?_⟩
  · intro z w h
    have e := congrFun h (⟨0,hn⟩ : Fin n)
    change z ^ (N:ℤ)^(0:ℕ) = w ^ (N:ℤ)^(0:ℕ) at e
    simpa using e
  · ext x
    constructor
    · intro h
      have hl : L ≤ H x := fun g hg => h g hg
      have hK : (L : Set T) ⊆ K x :=
        (isPreconnected_range (curve_cont n N)).subset_connectedComponentIn
          (show (1:T) ∈ L from L.one_mem) hl
      have ht : H x = ⊤ := by
        by_contra hp
        exact hN (mem_iUnion₂.mpr ⟨K x,⟨x,rfl⟩,hK,⟨x,rfl,hp⟩⟩)
      intro g
      change g ∈ H x
      rw [ht]; trivial
    · exact fun h g _ => h g
