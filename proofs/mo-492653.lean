import OMAStatements.S_mo_492653

namespace OMA.P_mo_492653

/-- The algebra on the basis `1, x, y, z, yz, zx, xy, t, s` (coordinates `0, …, 8`). -/
structure A9 : Type where
  v : Fin 9 → ℚ

/-- Coordinates of the product. -/
def mulV (a b : Fin 9 → ℚ) : Fin 9 → ℚ :=
  ![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 0 * b 3 + a 3 * b 0,
    a 0 * b 4 + a 4 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 5 + a 5 * b 0 + a 3 * b 1 - a 1 * b 3,
    a 0 * b 6 + a 6 * b 0 + a 1 * b 2 - a 2 * b 1,
    a 0 * b 7 + a 7 * b 0,
    a 0 * b 8 + a 8 * b 0 + a 1 * b 4 + a 4 * b 1 + a 2 * b 5 + a 5 * b 2 + a 3 * b 6 +
      a 6 * b 3 + a 7 * b 7 + a 7 * b 1]

/-- Coordinates of the unit. -/
def oneV : Fin 9 → ℚ := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

theorem ext9 {a b : A9} (h : ∀ i, a.v i = b.v i) : a = b := by
  cases a
  cases b
  congr
  funext i
  exact h i

instance : Add A9 := ⟨fun a b => ⟨a.v + b.v⟩⟩
instance : Mul A9 := ⟨fun a b => ⟨mulV a.v b.v⟩⟩
instance : Neg A9 := ⟨fun a => ⟨-a.v⟩⟩
instance : Zero A9 := ⟨⟨0⟩⟩
instance : One A9 := ⟨⟨oneV⟩⟩

@[simp] theorem add_v (a b : A9) : (a + b).v = a.v + b.v := rfl
@[simp] theorem mul_v (a b : A9) : (a * b).v = mulV a.v b.v := rfl
@[simp] theorem neg_v (a : A9) : (-a).v = -a.v := rfl
@[simp] theorem zero_v : (0 : A9).v = 0 := rfl
@[simp] theorem one_v : (1 : A9).v = oneV := rfl

instance instRing : Ring A9 := Ring.ofMinimalAxioms
  (fun a b c => by refine ext9 fun i => ?_; simp [add_assoc])
  (fun a => by refine ext9 fun i => ?_; simp)
  (fun a => by refine ext9 fun i => ?_; simp)
  (fun a b c => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV] <;> ring)
  (fun a => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV, oneV])
  (fun a => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV, oneV])
  (fun a b c => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV] <;> ring)
  (fun a b c => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV] <;> ring)

@[simp] theorem sub_v (a b : A9) : (a - b).v = a.v - b.v := by
  rw [sub_eq_add_neg, add_v, neg_v, sub_eq_add_neg]

instance instModule : Module ℚ A9 where
  smul c a := ⟨c • a.v⟩
  one_smul a := by refine ext9 fun i => ?_; show (1 : ℚ) * a.v i = a.v i; ring
  mul_smul c d a := by refine ext9 fun i => ?_; show (c * d) * a.v i = c * (d * a.v i); ring
  smul_zero c := by refine ext9 fun i => ?_; show c * 0 = 0; ring
  smul_add c a b := by refine ext9 fun i => ?_; show c * (a.v i + b.v i) = c * a.v i + c * b.v i; ring
  add_smul c d a := by refine ext9 fun i => ?_; show (c + d) * a.v i = c * a.v i + d * a.v i; ring
  zero_smul a := by refine ext9 fun i => ?_; show (0 : ℚ) * a.v i = 0; ring

@[simp] theorem smul_v (c : ℚ) (a : A9) : (c • a).v = c • a.v := rfl

instance instAlgebra : Algebra ℚ A9 := Algebra.ofModule
  (fun c a b => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV] <;> ring)
  (fun c a b => by refine ext9 fun i => ?_; fin_cases i <;> simp [mulV] <;> ring)

/-- `A9` is `ℚ⁹` as a vector space. -/
def vEquiv : A9 ≃ₗ[ℚ] (Fin 9 → ℚ) where
  toFun a := a.v
  invFun w := ⟨w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℚ A9 := LinearEquiv.finiteDimensional vEquiv.symm

/-- The basis vectors. -/
def e (i : Fin 9) : A9 := ⟨Pi.single i 1⟩

/-- The coefficient of `s`. -/
def lam (a : A9) : ℚ := a.v 8

theorem selfInjective : OMA.S_mo_492653.SelfInjective ℚ A9 := by
  let φ : A9 →ₗ[ℚ] Module.Dual ℚ A9 := LinearMap.mk₂ ℚ (fun a b => (a * b).v 8)
    (fun a a' b => by simp [add_mul])
    (fun c a b => by simp [mulV])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mulV])
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hb : ∀ j, (a * e j).v 8 = 0 := fun j => LinearMap.congr_fun ha (e j)
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    have h4 := hb 4
    have h5 := hb 5
    have h6 := hb 6
    have h7 := hb 7
    have h8 := hb 8
    simp [mulV, e, Pi.single_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine ext9 fun i => ?_
    fin_cases i <;> simp <;> linarith
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · exact (Subspace.dual_finrank_eq).symm
  refine ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun a r b => ?_⟩
  show ((a * r) * b).v 8 = (a * (r * b)).v 8
  rw [mul_assoc]

/-- The left ideal of elements with zero constant term. -/
def J : Ideal A9 where
  carrier := {a | a.v 0 = 0}
  add_mem' {a b} ha hb := by
    show a.v 0 + b.v 0 = 0
    rw [show a.v 0 = 0 from ha, show b.v 0 = 0 from hb]
    ring
  zero_mem' := rfl
  smul_mem' c a ha := by
    show (c * a).v 0 = 0
    have ha' : a.v 0 = 0 := ha
    simp [mulV, ha']

theorem mem_J (a : A9) : a ∈ J ↔ a.v 0 = 0 := Iff.rfl

theorem left_inv (a : A9) (ha : a.v 0 ≠ 0) : ∃ b : A9, b * a = 1 := by
  refine ⟨⟨![1 / a.v 0, -a.v 1 / a.v 0 ^ 2, -a.v 2 / a.v 0 ^ 2, -a.v 3 / a.v 0 ^ 2,
    -a.v 4 / a.v 0 ^ 2, -a.v 5 / a.v 0 ^ 2, -a.v 6 / a.v 0 ^ 2, -a.v 7 / a.v 0 ^ 2,
    -a.v 8 / a.v 0 ^ 2 + (2 * a.v 1 * a.v 4 + 2 * a.v 2 * a.v 5 + 2 * a.v 3 * a.v 6 +
      a.v 7 ^ 2 + a.v 1 * a.v 7) / a.v 0 ^ 3]⟩, ?_⟩
  refine ext9 fun i => ?_
  fin_cases i <;> simp [mulV, oneV] <;> field_simp <;> ring

theorem top_of_mem (I : Ideal A9) (a : A9) (haI : a ∈ I) (ha : a.v 0 ≠ 0) : I = ⊤ := by
  obtain ⟨b, hb⟩ := left_inv a ha
  rw [Ideal.eq_top_iff_one]
  rw [← hb]
  exact I.smul_mem b haI

theorem J_ne_top : J ≠ ⊤ := by
  intro h
  have : (1 : A9) ∈ J := h ▸ Submodule.mem_top
  rw [mem_J] at this
  simp [oneV] at this

theorem le_J (I : Ideal A9) (hI : I ≠ ⊤) : I ≤ J := by
  intro a ha
  by_contra h
  exact hI (top_of_mem I a ha h)

theorem J_coatom : IsCoatom J := by
  refine ⟨J_ne_top, fun I hI => ?_⟩
  obtain ⟨a, haI, haJ⟩ := SetLike.exists_of_lt hI
  exact top_of_mem I a haI haJ

theorem isLocal : ∃! I : Ideal A9, IsCoatom I :=
  ⟨J, J_coatom, fun I hI => ((hI.le_iff.1 (le_J I hI.1)).resolve_left J_ne_top).symm⟩

theorem not_symmetric : ¬ OMA.S_mo_492653.Symmetric ℚ A9 := by
  rintro ⟨φ, h1, h2⟩
  have hφ : ∀ r b : A9, φ 1 (r * b) = φ 1 (b * r) := by
    intro r b
    have e1 := h1 1 r b
    have e2 := h2 1 r b
    rw [one_mul] at e1
    rw [mul_one] at e2
    rw [← e1, e2]
  have hs : φ 1 (e 8) = 0 := by
    have := hφ (e 7) (e 1)
    have hts : e 7 * e 1 = e 8 := by
      refine ext9 fun i => ?_
      fin_cases i <;> simp [mulV, e, Pi.single_apply]
    have hst : e 1 * e 7 = 0 := by
      refine ext9 fun i => ?_
      fin_cases i <;> simp [mulV, e, Pi.single_apply]
    rw [hts, hst, map_zero] at this
    exact this
  have hzero : φ (e 8) = 0 := by
    ext b
    have e1 := h1 1 (e 8) b
    rw [one_mul] at e1
    rw [e1]
    have hsb : e 8 * b = b.v 0 • e 8 := by
      refine ext9 fun i => ?_
      fin_cases i <;> simp [mulV, e, Pi.single_apply]
    rw [hsb, map_smul, hs, smul_zero]
    rfl
  have : e 8 = 0 := φ.injective (by rw [hzero, map_zero])
  have := congrArg (fun a : A9 => a.v 8) this
  simp [e] at this

/-- The commutator space is the kernel of the coordinates `0, 1, 2, 3, 7`. -/
def P : A9 →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun a := ![a.v 0, a.v 1, a.v 2, a.v 3, a.v 7]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

theorem P_surj : Function.Surjective P := by
  intro w
  refine ⟨⟨![w 0, w 1, w 2, w 3, 0, 0, 0, w 4, 0]⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

theorem comm_eq_ker : OMA.S_mo_492653.commutators ℚ A9 = LinearMap.ker P := by
  apply le_antisymm
  · rw [OMA.S_mo_492653.commutators, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    show P (a * b - b * a) = 0
    ext i
    fin_cases i <;> simp [P, mulV] <;> ring
  · intro a ha
    have ha' : P a = 0 := ha
    have c0 : a.v 0 = 0 := congrFun ha' 0
    have c1 : a.v 1 = 0 := congrFun ha' 1
    have c2 : a.v 2 = 0 := congrFun ha' 2
    have c3 : a.v 3 = 0 := congrFun ha' 3
    have c7 : a.v 7 = 0 := congrFun ha' 4
    have mem : ∀ x y : A9, x * y - y * x ∈ OMA.S_mo_492653.commutators ℚ A9 :=
      fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
    have hdecomp : a = ((a.v 4 / 2) • (e 2 * e 3 - e 3 * e 2) +
        (a.v 5 / 2) • (e 3 * e 1 - e 1 * e 3)) +
        ((a.v 6 / 2) • (e 1 * e 2 - e 2 * e 1) + a.v 8 • (e 7 * e 1 - e 1 * e 7)) := by
      refine ext9 fun i => ?_
      fin_cases i <;> simp [mulV, e, Pi.single_apply, c0, c1, c2, c3, c7] <;> ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem _ _)) (Submodule.smul_mem _ _ (mem _ _)))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem _ _)) (Submodule.smul_mem _ _ (mem _ _)))

/-- The center is `ℚ⁵` through the coordinates `0, 4, 5, 6, 8`. -/
def centerEquiv : ↥(Subalgebra.center ℚ A9) ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun z := ![z.1.v 0, z.1.v 4, z.1.v 5, z.1.v 6, z.1.v 8]
  invFun w := ⟨⟨![w 0, 0, 0, 0, w 1, w 2, w 3, 0, w 4]⟩, by
    rw [Subalgebra.mem_center_iff]
    intro b
    refine ext9 fun i => ?_
    fin_cases i <;> simp [mulV] <;> ring⟩
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    rw [Subalgebra.mem_center_iff] at hz
    have h1 := congrArg (fun a : A9 => a.v) (hz (e 1))
    have h2 := congrArg (fun a : A9 => a.v) (hz (e 2))
    have h15 := congrFun h1 5
    have h16 := congrFun h1 6
    have h18 := congrFun h1 8
    have h26 := congrFun h2 6
    simp [mulV, e, Pi.single_apply] at h15 h16 h18 h26
    apply Subtype.ext
    refine ext9 fun i => ?_
    fin_cases i <;> simp <;> linarith
  right_inv w := by ext i; fin_cases i <;> rfl

theorem iso : Nonempty (↥(Subalgebra.center ℚ A9) ≃ₗ[ℚ]
    A9 ⧸ OMA.S_mo_492653.commutators ℚ A9) :=
  ⟨centerEquiv.trans ((Submodule.quotEquivOfEq _ _ comm_eq_ker).trans
    (P.quotKerEquivOfSurjective P_surj)).symm⟩

theorem disproof : ¬ (type_of% @OMA.S_mo_492653.main) := by
  intro h
  exact not_symmetric ((h ℚ A9 selfInjective isLocal).2 iso)

end OMA.P_mo_492653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492653.main) := OMA.P_mo_492653.disproof
