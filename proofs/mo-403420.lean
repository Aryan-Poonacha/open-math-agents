import OMAStatements.S_mo_403420
open Set MeasureTheory Metric
open scoped ENNReal
namespace TorusDirichlet

theorem close_centers {m : ℕ} {ι : Type} [Fintype ι] [Nontrivial ι]
    (f : ι → Fin m → UnitAddCircle) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hvol : (Fintype.card ι : ℝ) * r ^ m = 1) :
    ∃ u v, u ≠ v ∧ dist (f u) (f v) ≤ r := by
  classical
  let B := fun u => closedBall (f u) (r / 2)
  have hr2 : 0 ≤ r/2 := by positivity
  have hb (u : ι) : volume (B u) = ENNReal.ofReal (r ^ m) := by
    rw [show B u = closedBall (f u) (r / 2) from rfl, volume_pi_closedBall _ hr2]
    simp [AddCircle.volume_closedBall, show 2 * (r / 2) = r by ring,
      min_eq_right hr1, ENNReal.ofReal_pow hr.le]
  by_contra! h
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro u v huv
    apply Set.disjoint_left.2
    intro x hx hy
    have h1 := mem_closedBall.mp hx
    have h2 := mem_closedBall.mp hy
    have h3 := dist_triangle_left (f u) (f v) x
    linarith [h u v huv]
  have hc (i : ι) : IsClosed (B i) := isClosed_closedBall
  have hmass : volume (⋃ i, B i) = 1 := by
    rw [measure_iUnion hd (fun i => (hc i).measurableSet), tsum_fintype]
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hvol, ENNReal.ofReal_one]
  have huniv : volume (univ : Set (Fin m → UnitAddCircle)) = 1 := by
    rw [← Set.pi_univ (α := fun _ : Fin m => UnitAddCircle) (univ : Set (Fin m)), volume_pi_pi]
    simp [AddCircle.measure_univ]
  have hh : (⋃ i, B i) = univ :=
    ((isClosed_iUnion_of_finite hc).measure_eq_univ_iff_eq (μ := volume)).mp (hmass.trans huniv.symm)
  have hsingle : Subsingleton ι := subsingleton_of_disjoint_isClosed_iUnion_eq_univ
    (fun i => ⟨f i, mem_closedBall_self hr2⟩) hd hc hh
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
  exact hxy (hsingle.allEq x y)


theorem avoids_value {m n : ℕ} (i : Fin m) (q : Fin n → ℤ) (hq : q ≠ 0)
    (b : ℝ) : ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)),
       (Matrix.mulVec A (fun j => (q j : ℝ))) i ≠ b := by
  classical
  let L : (Fin m → Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ j, A i j * (q j : ℝ)
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  let S := (affineSpan ℝ ({b} : Set ℝ)).comap L.toAffineMap
  have mem (A : Fin m → Fin n → ℝ) : A ∈ S ↔ L A = b := by
    change L A ∈ affineSpan ℝ ({b} : Set ℝ) ↔ _
    exact AffineSubspace.mem_affineSpan_singleton _ _
  have proper : S ≠ ⊤ := by
    intro hs
    have allval (A : Fin m → Fin n → ℝ) : L A = b :=
      (mem A).mp (hs.symm ▸ AffineSubspace.mem_top ℝ _ A)
    have bz : b = 0 := by simpa using (allval 0).symm
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra! h
      exact hq (funext h)
    have hb := allval (fun _ t => if t = j then 1 else 0)
    simp [L, ite_mul, bz] at hb
    exact hj hb
  change ∀ᵐ (A : Fin m → Fin n → ℝ) ∂volume, L A ≠ b
  rw [ae_iff]
  have heq : {A | ¬ L A ≠ b} = (S : Set _) := by
    ext A
    simpa using (mem A).symm
  rw [heq]
  exact Measure.addHaar_affineSubspace volume S proper

end TorusDirichlet
open TorusDirichlet
theorem OMA.solution : type_of% @OMA.S_mo_403420.main := by
  classical
  intro m n hm hn _
  let r (k : ℕ) := (1 / (k : ℝ) ^ n) ^ ((m : ℝ)⁻¹)
  have good : ∀ᵐ (A : Fin m → Fin n → ℝ) ∂volume, ∀ (k : ℕ) (i : Fin m)
      (q : {q : Fin n → ℤ // q ≠ 0}) (z : ℤ),
      Matrix.mulVec A (fun j => (q.val j : ℝ)) i ≠ (z : ℝ) + r k ∧
      Matrix.mulVec A (fun j => (q.val j : ℝ)) i ≠ (z : ℝ) - r k := by
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro z
    exact (avoids_value i q.val q.property _).and (avoids_value i q.val q.property _)
  filter_upwards [good] with A hA
  refine ⟨2, fun T hT => ?_⟩
  have hex : ∃ k : ℕ, T ≤ (k : ℝ)^n := by
    obtain ⟨k,hk⟩ := exists_nat_gt T
    exact ⟨k, hk.le.trans (le_self_pow₀ (by linarith) hn.ne')⟩
  let k := Nat.find hex
  have hk : T ≤ (k : ℝ)^n := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all [zero_pow hn.ne'] <;> linarith
  have hprev : ((k-1 : ℕ) : ℝ)^n < T :=
    lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  have kr : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr : 0 < r k := Real.rpow_pos_of_pos (by positivity) _
  have hrpow : (r k)^m = 1 / (k : ℝ)^n :=
    Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have hr1 : r k ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hr.le zero_le_one hm.ne').mp
    rw [one_pow, hrpow]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ kr.le)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk2
  let a (u : Fin n → Fin k) := Matrix.mulVec A (fun j => ((u j).val : ℝ))
  let f (u : Fin n → Fin k) (i : Fin m) : UnitAddCircle := ((a u i : ℝ) : UnitAddCircle)
  obtain ⟨u,v,huv,hd⟩ := close_centers f (r k) hr hr1 (by
    simp [hrpow, show (k : ℝ) ≠ 0 by linarith])
  let q (j : Fin n) : ℤ := ((u j).val : ℤ) - ((v j).val : ℤ)
  have hq0 : q ≠ 0 := by
    intro hq
    apply huv
    funext j
    apply Fin.ext
    have hj := congrFun hq j
    change ((u j).val : ℤ) - (v j).val = 0 at hj
    exact_mod_cast sub_eq_zero.mp hj
  let b := Matrix.mulVec A (fun j => (q j : ℝ))
  have hb : b = a u - a v := by
    dsimp [b, a, q]
    rw [← Matrix.mulVec_sub]
    congr 1
    ext j
    simp
  let p (i : Fin m) : ℤ := round (b i)
  refine ⟨p, q, fun h => hq0 (congrArg Prod.snd h), ?_, ?_⟩
  · apply lt_of_lt_of_le _ (one_div_le_one_div_of_le (by linarith : 0 < T) hk)
    rw [← hrpow]
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne').mpr
    apply (pi_norm_lt_iff hr).mpr
    intro i
    have hi := (dist_le_pi_dist (f u) (f v) i).trans hd
    change dist ((a u i : ℝ) : UnitAddCircle) ((a v i : ℝ) : UnitAddCircle) ≤ r k at hi
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hi
    have hbi : b i = a u i - a v i := congrFun hb i
    rw [← hbi] at hi
    change |b i - (p i : ℝ)| < r k
    apply lt_of_le_of_ne hi
    have ha := hA k i ⟨q, hq0⟩ (p i)
    change b i ≠ (p i : ℝ) + r k ∧ b i ≠ (p i : ℝ) - r k at ha
    intro h
    rcases le_total (p i : ℝ) (b i) with hp | hp
    · rw [abs_of_nonneg (sub_nonneg.mpr hp)] at h
      exact ha.1 (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.mpr hp)] at h
      exact ha.2 (by linarith)
  · apply lt_of_le_of_lt _ hprev
    apply pow_le_pow_left₀ (norm_nonneg _) _
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro j
    change |(q j : ℝ)| ≤ ((k-1 : ℕ) : ℝ)
    dsimp [q]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    apply abs_le.mpr
    constructor
    · have hv : (v j).val ≤ k-1 := by have := (v j).isLt; omega
      have hv' : ((v j).val : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast hv
      linarith [Nat.cast_nonneg (α := ℝ) (u j).val]
    · have hu : (u j).val ≤ k-1 := by have := (u j).isLt; omega
      have hu' : ((u j).val : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast hu
      linarith [Nat.cast_nonneg (α := ℝ) (v j).val]
