import OMAStatements.S_mo_259006
open Matrix Polynomial
namespace RegularRoots

def columns {G K : Type*} [Group G] (b : G → K) : Matrix G G K :=
  Matrix.of fun i j => b (j⁻¹ * i)

lemma translates {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Algebra ℚ K] (b : G → K) (B : Matrix G G ℚ) (hd : (columns b).det ≠ 0)
    (hB : B.map (algebraMap ℚ K) * columns b = columns b * diagonal b)
    (s : K ≃ₐ[ℚ] K) : ∃ g, ∀ k, s (b k) = b (k*g) := by
  classical
  let Q := columns b
  let R := columns (fun i => s (b i))
  let D := diagonal b
  let D' := diagonal (fun i => s (b i))
  let A := B.map (algebraMap ℚ K)
  let N := Q⁻¹ * R
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hd
  have hn : Q * N = R := Matrix.mul_nonsing_inv_cancel_left Q R hu
  have cancel {X Y : Matrix G G K} (h : Q * X = Q * Y) : X = Y := by
    simpa only [Matrix.nonsing_inv_mul_cancel_left Q _ hu] using congrArg (Q⁻¹ * ·) h
  let S : Matrix G G K →+* Matrix G G K := s.toRingHom.mapMatrix
  have hA : S A = A := by
    ext i j
    exact s.commutes _
  have hQ : S Q = R := rfl
  have hD : S D = D' := by
    ext i j
    change s (diagonal b i j) = diagonal _ i j
    by_cases hij : i = j <;> simp [hij]
  have hb : A * Q = Q * D := hB
  have hR : A * R = R * D' := by
    simpa only [map_mul, hA, hQ, hD] using congrArg S hb
  have inter : D * N = N * D' := by
    apply cancel
    rw [← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, hn, ← Matrix.mul_assoc, hn, hR]
  have invariant (k : G) : ∀ i j, N (k*i) (k*j) = N i j := by
    let shift := Matrix.reindexRingEquiv K (Equiv.mulLeft k).symm
    have hs (x : G → K) : shift (columns x) = columns x := by
      ext i j
      change x ((k*j)⁻¹ * (k*i)) = x (j⁻¹ * i)
      simp [mul_assoc]
    have hf : shift N = N := by
      apply cancel
      have eq := congrArg shift hn
      rw [map_mul, show shift Q = Q from hs b, show shift R = R from hs _] at eq
      exact eq.trans hn.symm
    exact fun i j => congrFun (congrFun hf i) j
  obtain ⟨g,hg⟩ : ∃ g, N g 1 ≠ 0 := by
    by_contra! none
    have bz (i : G) : b i = 0 := by
      have hh := congrFun (congrFun hn i) 1
      change (Q*N) i 1 = s (b (1⁻¹ * i)) at hh
      simpa [Matrix.mul_apply, none] using hh.symm
    have zq : columns b = 0 := by ext i j; exact bz _
    exact hd (by simp [zq])
  refine ⟨g, fun k => ?_⟩
  have nz : N (k*g) k ≠ 0 := by simpa using (invariant k g 1).trans_ne hg
  have eq := congrFun (congrFun inter (k*g)) k
  change (diagonal b * N) (k*g) k = (N * diagonal (fun i => s (b i))) (k*g) k at eq
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (N _ _)] at eq
  exact (mul_right_cancel₀ nz eq).symm

end RegularRoots
namespace RegularRoots

lemma iso_of_translations {G : Type*} [Group G] (p : ℚ[X]) (hp : Irreducible p)
    (e : G ≃ p.rootSet p.SplittingField)
    (hs : ∀ s : p.Gal, ∃ g, ∀ k, s (e k : p.SplittingField) = e (k*g)) :
    Nonempty (p.Gal ≃* G) := by
  classical
  let b (k : G) : p.SplittingField := e k
  have inj : Function.Injective b := Subtype.val_injective.comp e.injective
  choose t ht using hs
  have act (s : p.Gal) (k : G) : s (b k) = b (k * t s) := ht s k
  have base (s : p.Gal) : s (b 1) = b (t s) := by simpa using act s 1
  let F : p.Gal →* G :=
    { toFun := fun s => (t s)⁻¹
      map_one' := by
        have a : b 1 = b (t 1) := base 1
        simp [← inj a]
      map_mul' := by
        intro s u
        have a : b (t (s*u)) = b (t u * t s) := by
          rw [← base]
          change s (u (b 1)) = _
          rw [base, act]
        rw [inj a, _root_.mul_inv_rev] }
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro s u he
    have htu : t s = t u := inv_injective he
    apply Polynomial.Gal.ext p
    intro x hx
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    have heq : b k = x := congrArg Subtype.val hk
    rw [← heq, act, act, htu]
  · intro g
    have hroot (k : G) := (Polynomial.mem_rootSet.mp (e k).property).2
    have hmin (k : G) := minpoly.eq_of_irreducible hp (hroot k)
    have : Normal ℚ p.SplittingField := Polynomial.SplittingField.instNormal p
    obtain ⟨s, he⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp
      ((hmin g⁻¹).symm.trans (hmin 1))
    refine ⟨s, ?_⟩
    change s (b 1) = b g⁻¹ at he
    have ht' := inj ((base s).symm.trans he)
    change (t s)⁻¹ = g
    simp [ht']

end RegularRoots
open RegularRoots OMA.S_mo_259006

theorem OMA.solution : type_of% @OMA.S_mo_259006.main := by
  classical
  intro G _ _ _ α hd B hB hp
  let p := B.charpoly
  have hd' := isUnit_iff_ne_zero.mpr hd
  have hpoly : p.map (algebraMap ℚ ℂ) = ∏ i, (X - C (α i)) := by
    rw [show p = B.charpoly from rfl, ← Matrix.charpoly_map, hB, Matrix.charpoly_mul_comm,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd', Matrix.charpoly_diagonal]
  have hroots : p.aroots ℂ = Finset.univ.val.map α := by
    rw [aroots_def, hpoly]
    convert (roots_multiset_prod_X_sub_C (Finset.univ.val.map α)) using 2
    simp only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  have distinct : Function.Injective α := by
    have hnod : (p.aroots ℂ).Nodup := nodup_roots hp.separable.map
    rw [hroots] at hnod
    exact fun i j hij => Multiset.inj_on_of_nodup_map hnod i (by simp) j (by simp) hij
  have rootmem (z : ℂ) : z ∈ p.rootSet ℂ ↔ ∃ i, α i = z := by
    rw [Polynomial.rootSet_def, hroots]
    simp
  let f (i : G) : p.rootSet ℂ := ⟨α i, (rootmem _).mpr ⟨i,rfl⟩⟩
  let ec := Equiv.ofBijective f (show Function.Bijective f from
    ⟨fun _ _ he => distinct (congrArg Subtype.val he), fun z => by
      obtain ⟨i,hi⟩ := (rootmem _).mp z.property
      exact ⟨i, Subtype.ext hi⟩⟩)
  have : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let K := p.SplittingField
  let er := Polynomial.Gal.rootsEquivRoots p ℂ
  let e := ec.trans er.symm
  let b (i : G) : K := (e i).val
  let φ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ p.SplittingField ℂ
  have emb (i : G) : φ (b i) = α i := by
    exact congrArg Subtype.val (er.apply_symm_apply (ec i))
  let S : Matrix G G K →+* Matrix G G ℂ := φ.toRingHom.mapMatrix
  have hq : S (columns b) = groupMat α := by ext i j; exact emb _
  have hdet : (columns b).det ≠ 0 := by
    intro he
    apply hd
    rw [← hq]
    change (φ.toRingHom.mapMatrix (columns b)).det = 0
    rw [← RingHom.map_det, he, map_zero]
  have hBk : B.map (algebraMap ℚ K) * columns b = columns b * diagonal b := by
    have hsA : S (B.map (algebraMap ℚ K)) = B.map (algebraMap ℚ ℂ) := by
      ext i j
      exact φ.commutes _
    have hsD : S (diagonal b) = diagonal α := by
      ext i j
      change φ (diagonal b i j) = diagonal α i j
      by_cases hij : i = j <;> simp [hij, emb]
    have hinj : Function.Injective S := by
      intro M N eMN
      ext i j
      exact φ.injective (congrFun (congrFun eMN i) j)
    apply hinj
    rw [map_mul, map_mul, hsA, hq, hsD, hB, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hd', Matrix.mul_one]
  apply iso_of_translations p hp e
  exact fun s => translates b B hdet hBk s
