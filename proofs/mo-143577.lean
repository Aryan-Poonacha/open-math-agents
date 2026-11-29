import OMAStatements.S_mo_143577

namespace AffineExample

def D := ℚˣ
instance : Group D := inferInstanceAs (Group ℚˣ)
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

noncomputable def scale (q : D) : ℝ := ((q : ℚˣ).val : ℚ)
theorem scale_one : scale 1 = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
theorem scale_mul (a b : D) : scale (a * b) = scale a * scale b := by
  change (((a : ℚˣ).val * (b : ℚˣ).val : ℚ) : ℝ) = _
  push_cast
  rfl
theorem scale_ne (a : D) : scale a ≠ 0 := by
  unfold scale
  exact_mod_cast (a : ℚˣ).ne_zero
theorem scale_inv (a : D) : scale a⁻¹ = (scale a)⁻¹ := by
  have h := scale_mul a⁻¹ a
  rw [inv_mul_cancel, scale_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

def G := ℝ × D
instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (ℝ × D))
instance : T2Space G := inferInstanceAs (T2Space (ℝ × D))
instance : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace (ℝ × D))
noncomputable instance : Group G where
  one := ((0, 1) : ℝ × D)
  mul a b := ((a.1 + scale a.2 * b.1, a.2 * b.2) : ℝ × D)
  inv a := ((-scale a.2⁻¹ * a.1, a.2⁻¹) : ℝ × D)
  one_mul a := by
    apply Prod.ext
    · change 0 + scale 1 * a.1 = a.1
      rw [scale_one]; ring
    · exact one_mul _
  mul_one a := by
    apply Prod.ext
    · change a.1 + scale a.2 * 0 = a.1
      ring
    · exact mul_one _
  mul_assoc a b c := by
    apply Prod.ext
    · change a.1 + scale a.2 * b.1 + scale (a.2 * b.2) * c.1 =
        a.1 + scale a.2 * (b.1 + scale b.2 * c.1)
      rw [scale_mul]; ring
    · exact mul_assoc _ _ _
  inv_mul_cancel a := by
    apply Prod.ext
    · change -scale a.2⁻¹ * a.1 + scale a.2⁻¹ * a.1 = 0
      ring
    · exact inv_mul_cancel _

noncomputable def tr (x : ℝ) : G := ((x, 1) : ℝ × D)
theorem tr_zero : tr 0 = 1 := rfl
theorem tr_add (x y : ℝ) : tr (x+y) = tr x * tr y := by
  apply Prod.ext
  · change x + y = x + scale 1 * y
    rw [scale_one, one_mul]
  · exact (mul_one _).symm

theorem tr_pow (x : ℝ) (n : ℕ) : tr x ^ n = tr ((n : ℝ) * x) := by
  induction n with
  | zero => simp [tr_zero]
  | succ n ih => rw [pow_succ, ih, ← tr_add, Nat.cast_succ, add_mul, one_mul]

theorem tr_conj (g : G) (x : ℝ) : g * tr x * g⁻¹ = tr (scale g.2 * x) := by
  apply Prod.ext
  · change g.1 + scale g.2 * x + scale (g.2 * 1) * (-scale g.2⁻¹ * g.1) = _
    rw [mul_one, scale_inv]
    change _ = scale g.2 * x
    field_simp [scale_ne]; ring
  · change g.2 * 1 * g.2⁻¹ = 1
    simp

theorem contTr : Continuous tr := continuous_id.prodMk continuous_const
instance : IsTopologicalGroup G where
  continuous_mul := by
    change Continuous (fun p : (ℝ × D) × (ℝ × D) =>
      (p.1.1 + scale p.1.2 * p.2.1, p.1.2 * p.2.2))
    have hs : Continuous scale := continuous_of_discreteTopology
    exact (continuous_fst.fst.add ((hs.comp continuous_fst.snd).mul continuous_snd.fst)).prodMk
      (continuous_fst.snd.mul continuous_snd.snd)
  continuous_inv := by
    change Continuous (fun a : ℝ × D => (-scale a.2⁻¹ * a.1, a.2⁻¹))
    have hs : Continuous (fun q : D => -scale q⁻¹) := continuous_of_discreteTopology
    exact ((hs.comp continuous_snd).mul continuous_fst).prodMk continuous_snd.inv

noncomputable def lattice : Multiplicative ℤ →* G where
  toFun k := tr (k.toAdd : ℝ)
  map_one' := by simpa using tr_zero
  map_mul' a b := by change tr ((a.toAdd + b.toAdd : ℤ) : ℝ) = _; push_cast; exact tr_add _ _

noncomputable abbrev H := lattice.range


theorem mem_tr (x : ℝ) : tr x ∈ H ↔ ∃ k : ℤ, (k : ℝ) = x := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k.toAdd, congrArg Prod.fst h⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩

theorem lattice_closed : IsClosed (H : Set G) := by
  have he : (H : Set G) = (Set.range ((↑) : ℤ → ℝ)) ×ˢ ({1} : Set D) := by
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k.toAdd, rfl⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, h⟩
      exact ⟨Multiplicative.ofAdd k, Prod.ext hk h.symm⟩
  rw [he]
  exact Real.isClosed_range_intCast.prod (isClosed_singleton)

theorem lattice_discrete : DiscreteTopology H := by
  change DiscreteTopology (Set.range (fun k : ℤ => tr (k : ℝ)))
  have he : Topology.IsEmbedding (fun k : ℤ => tr (k : ℝ)) :=
    (isEmbedding_prodMkLeft (1 : D)).comp Real.isClosedEmbedding_intCast.isEmbedding
  exact he.toHomeomorph.discreteTopology

theorem lattice_infinite : Infinite H := by
  apply Infinite.of_injective (fun k : ℤ => lattice.rangeRestrict (Multiplicative.ofAdd k))
  intro a b h
  have hp := congrArg (fun z : H => (z.val : ℝ × D).1) h
  change (a : ℝ) = (b : ℝ) at hp
  exact_mod_cast hp

theorem commensurates (g : G) : (H.map (MulAut.conj g).toMonoidHom).relIndex H ≠ 0 := by
  let q : ℚ := (g.2 : ℚˣ).val
  have hq : q ≠ 0 := (g.2 : ℚˣ).ne_zero
  let K := (H.map (MulAut.conj g).toMonoidHom).comap lattice
  change (H.map (MulAut.conj g).toMonoidHom).relIndex lattice.range ≠ 0
  rw [← Subgroup.index_comap]
  change K.index ≠ 0
  let L := (AddSubgroup.zmultiples q.num).toSubgroup
  have hd : L.index ≠ 0 := by
    change (AddSubgroup.zmultiples q.num).index ≠ 0
    rw [Int.index_zmultiples]
    simpa using hq
  apply ne_zero_of_dvd_ne_zero hd (Subgroup.index_dvd_of_le (H := L) (K := K) ?_)
  intro a ha
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z • q.num = a.toAdd := ha
  refine ⟨tr ((z * (q.den : ℤ) : ℤ) : ℝ), (mem_tr _).2 ⟨_, rfl⟩, ?_⟩
  change g * tr _ * g⁻¹ = tr _
  rw [tr_conj]
  apply congrArg tr
  change (q : ℝ) * ((z * (q.den : ℤ) : ℤ) : ℝ) = (a.toAdd : ℝ)
  rw [← hz, zsmul_eq_mul]
  push_cast
  have h : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast q.mul_den_eq_num
  linarith only [congrArg (fun t : ℝ => (z : ℝ) * t) h]

theorem uniform_power {T : Type} [Group T] (K : Subgroup T) (h : K.index ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : T, x ^ d ∈ K := by
  let : K.FiniteIndex := ⟨h⟩
  exact ⟨K.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun x => K.normalCore_le (K.normalCore.pow_index_mem x)⟩

theorem not_near (N : Subgroup G) (hn : N.Normal) (h : H.Commensurable N) : False := by
  obtain ⟨m, hm, hmul⟩ := uniform_power (N.subgroupOf H) h.2
  obtain ⟨d, hd, hpow⟩ := uniform_power (H.subgroupOf N) h.1
  have h1 : tr 1 ∈ H := (mem_tr _).2 ⟨1, by norm_num⟩
  have hx := hmul ⟨tr 1, h1⟩
  change tr 1 ^ m ∈ N at hx
  rw [tr_pow, mul_one] at hx
  let q : ℚ := (2 * (m : ℚ) * (d : ℚ))⁻¹
  have hq : q ≠ 0 := by dsimp [q]; positivity
  let u : D := Units.mk0 q hq
  let g : G := ((0, u) : ℝ × D)
  have hy := hn.conj_mem (tr m) hx g
  rw [tr_conj] at hy
  have hz := hpow ⟨_, hy⟩
  change tr (scale g.2 * (m : ℝ)) ^ d ∈ H at hz
  rw [tr_pow] at hz
  obtain ⟨k, hk⟩ := (mem_tr _).1 hz
  have hu : scale g.2 = (2 * (m : ℝ) * (d : ℝ))⁻¹ := by
    change (q : ℝ) = _
    simp [q]
  rw [hu] at hk
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hf : (k : ℝ) * 2 = 1 := by
    rw [hk]
    field_simp
  have : k * 2 = (1 : ℤ) := by exact_mod_cast hf
  omega

theorem tr_ne : tr 1 ≠ tr 0 := by
  intro h
  have h' : (1 : ℝ) = 0 := congrArg Prod.fst h
  norm_num at h'

theorem nondiscrete : ¬ DiscreteTopology G := by
  intro h
  exact tr_ne ((inferInstance : PreconnectedSpace ℝ).constant contTr)

end AffineExample

open AffineExample in
theorem OMA.solution : type_of% @OMA.S_mo_143577.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    nondiscrete, H, lattice_closed, lattice_discrete, lattice_infinite, commensurates, not_near, ?_⟩
  rintro ⟨A, B, ga, gb, ta, tb, _, _, da, _, _, e, he, _, hh⟩
  have hc : Continuous (fun x : ℝ => (e (tr x)).1) := (he.comp contTr).fst
  have ha : (e (tr 1)).1 = (e (tr 0)).1 := (inferInstance : PreconnectedSpace ℝ).constant hc
  have hb := hh (tr 1) ((mem_tr 1).2 ⟨1, by norm_num⟩)
  apply tr_ne
  apply e.injective
  exact Prod.ext ha (by rw [tr_zero, e.map_one]; exact hb)
