import OMAStatements.S_mo_321490

namespace CongruenceIndex

open OMA.S_mo_321490
open Matrix

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {p n : ℕ} [Fact p.Prime]

noncomputable def shape (n : ℕ) (X : Mat (PadicInt p)) : Mat (PadicInt p) :=
  1 + (p : PadicInt p) ^ n • X

lemma mem_level (u : (Mat (PadicInt p))ˣ) :
    u ∈ congruence p n ↔ ∃ X, u.val = shape n X := by
  let f := PadicInt.toZModPow (p := p) n
  change Units.map f.mapMatrix.toMonoidHom u = 1 ↔ _
  rw [Units.ext_iff]
  change f.mapMatrix u.val = 1 ↔ _
  rw [← map_one f.mapMatrix, ← sub_eq_zero, ← map_sub]
  have hz (x : PadicInt p) : f x = 0 ↔ (p : PadicInt p)^n ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hd (i j : Fin 2) : ∃ y, (u.val - 1) i j = (p : PadicInt p)^n * y :=
      (hz _).mp (congrArg (fun M : Mat (ZMod (p^n)) => M i j) h)
    choose X hX using hd
    refine ⟨Matrix.of X, ?_⟩
    ext i j
    simpa [shape, sub_eq_iff_eq_add, add_comm] using hX i j
  · rintro ⟨X, hX⟩
    ext i j
    apply (hz _).mpr
    exact ⟨X i j, by simp [hX, shape]⟩

def matVal (u : congruence p n) : Mat (PadicInt p) := u.val.val

noncomputable def coeff (u : congruence p n) : Mat (PadicInt p) :=
  ((mem_level u.val).mp u.property).choose

lemma expand (u : congruence p n) : matVal u = shape n (coeff u) :=
  ((mem_level u.val).mp u.property).choose_spec

lemma scale_ne_zero (p n : ℕ) [Fact p.Prime] : (p : PadicInt p)^n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma shape_injective : Function.Injective (shape (p := p) n) := by
  intro X Y h
  have he := add_left_cancel (show 1 + (p : PadicInt p)^n • X = 1 + (p : PadicInt p)^n • Y from h)
  ext i j
  exact mul_left_cancel₀ (scale_ne_zero p n) (congrArg (fun M : Mat (PadicInt p) => M i j) he)

lemma shape_mul (X Y : Mat (PadicInt p)) :
    shape n X * shape n Y = shape n (X + Y + (p : PadicInt p)^n • (X * Y)) := by
  simp [shape, add_mul, mul_add, smul_add, add_assoc, add_comm, add_left_comm]

lemma coeff_mul (a b : congruence p n) :
    coeff (a * b) = coeff a + coeff b + (p : PadicInt p)^n • (coeff a * coeff b) := by
  apply shape_injective
  rw [← expand, ← shape_mul, ← expand, ← expand]
  rfl

lemma unit_shape (hn : 0 < n) (X : Mat (PadicInt p)) : IsUnit (shape n X) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  let f := PadicInt.toZMod (p := p)
  have hp : f ((p : PadicInt p)^n) = 0 := by simp [f, hn.ne']
  have hM : f.mapMatrix (shape n X) = 1 := by
    rw [shape, map_add, map_one]
    have hz : f.mapMatrix ((p : PadicInt p)^n • X) = 0 := by
      ext i j
      change f ((p : PadicInt p)^n * X i j) = 0
      rw [map_mul, hp, zero_mul]
    rw [hz, add_zero]
  by_contra hd
  have hker : (shape n X).det ∈ RingHom.ker f := by
    rw [PadicInt.ker_toZMod]
    exact hd
  have := RingHom.mem_ker.mp hker
  rw [f.map_det, hM, Matrix.det_one] at this
  exact one_ne_zero this

noncomputable def elem (hn : 0 < n) (X : Mat (PadicInt p)) : congruence p n :=
  ⟨(unit_shape hn X).unit, (mem_level _).mpr ⟨X, (unit_shape hn X).unit_spec⟩⟩

lemma coeff_elem (hn : 0 < n) (X : Mat (PadicInt p)) : coeff (elem hn X) = X := by
  apply shape_injective
  rw [← expand]
  exact (unit_shape hn X).unit_spec

noncomputable def residue (X : Mat (PadicInt p)) : Mat (ZMod p) := PadicInt.toZMod.mapMatrix X

lemma residue_mul_coeff (hn : 0 < n) (a b : congruence p n) :
    residue (coeff (a*b)) = residue (coeff a) + residue (coeff b) := by
  rw [coeff_mul]
  ext i j
  simp [residue, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hn.ne']

noncomputable def layer (hn : 0 < n) :
    congruence p n →* Multiplicative (Mat (ZMod p)) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (residue (coeff a)))
    (fun a b => congrArg Multiplicative.ofAdd (residue_mul_coeff hn a b))

lemma level_succ (a : congruence p n) :
    a.val ∈ congruence p (n + 1) ↔ residue (coeff a) = 0 := by
  rw [mem_level]
  have hz (x : PadicInt p) : PadicInt.toZMod x = 0 ↔ (p : PadicInt p) ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  have step (X : Mat (PadicInt p)) : shape (n+1) X = shape n ((p : PadicInt p) • X) := by
    simp [shape, pow_succ, smul_smul]
  constructor
  · rintro ⟨X, hX⟩
    have hcoeff : coeff a = (p : PadicInt p) • X :=
      shape_injective ((expand a).symm.trans (hX.trans (step X)))
    ext i j
    change PadicInt.toZMod (coeff a i j) = 0
    rw [hcoeff]
    exact (hz _).mpr ⟨X i j, rfl⟩
  · intro h
    have hd (i j : Fin 2) : ∃ y, coeff a i j = (p : PadicInt p) * y :=
      (hz _).mp (congrArg (fun M : Mat (ZMod p) => M i j) h)
    choose X hX using hd
    refine ⟨Matrix.of X, (expand a).trans ?_⟩
    rw [step]
    exact congrArg (shape n) (Matrix.ext hX)

lemma central_coeff (hn : 0 < n) (a : congruence p n) :
    a ∈ Subgroup.center (congruence p n) ↔ coeff a ∈ Set.range (Matrix.scalar (Fin 2)) := by
  have commute_iff (b : congruence p n) :
      b*a = a*b ↔ coeff b * coeff a = coeff a * coeff b := by
    constructor
    · intro h
      have he := congrArg coeff h
      rw [coeff_mul, coeff_mul, add_comm (coeff b) (coeff a)] at he
      have hscale := add_left_cancel he
      ext i j
      exact mul_left_cancel₀ (scale_ne_zero p n)
        (congrArg (fun M : Mat (PadicInt p) => M i j) hscale)
    · intro h
      apply Subtype.ext
      apply Units.ext
      change matVal (b*a) = matVal (a*b)
      rw [expand, expand (a*b), coeff_mul, coeff_mul, h, add_comm (coeff b) (coeff a)]
  rw [Subgroup.mem_center_iff]
  constructor
  · intro ha
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j _
    change Matrix.single i j 1 * coeff a = coeff a * Matrix.single i j 1
    simpa only [coeff_elem] using (commute_iff _).mp (ha (elem hn (Matrix.single i j 1)))
  · rintro ⟨r, hr⟩ b
    apply (commute_iff b).mpr
    rw [← hr]
    exact (Matrix.scalar_commute r (fun y => mul_comm r y) (coeff b)).symm

def coords (R : Type*) [CommRing R] : Mat R →+ (R × R × R) where
  toFun X := (X 0 1, X 1 0, X 0 0 - X 1 1)
  map_zero' := by simp
  map_add' X Y := by
    ext <;> simp [Matrix.add_apply]
    abel

noncomputable def project (hn : 0 < n) :
    congruence p n →* Multiplicative (ZMod p × ZMod p × ZMod p) :=
  (coords (ZMod p)).toMultiplicative.comp (layer hn)

lemma project_surjective (hn : 0 < n) : Function.Surjective (project (p := p) hn) := by
  rintro ⟨a, b, d⟩
  obtain ⟨A, hA⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
  obtain ⟨B, hB⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) b
  obtain ⟨D, hD⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) d
  refine ⟨elem hn !![D,A;B,0], ?_⟩
  change (coords (ZMod p)) (residue (coeff (elem hn _))) = _
  rw [coeff_elem]
  simp [coords, residue, hA, hB, hD, RingHom.mapMatrix_apply]

lemma coords_zero_iff {R : Type*} [CommRing R] (X : Mat R) :
    coords R X = 0 ↔ X = Matrix.scalar (Fin 2) (X 1 1) := by
  constructor
  · intro h
    have h01 := congrArg Prod.fst h
    have h10 := congrArg (fun y : R × R × R => y.2.1) h
    have hdiag := congrArg (fun y : R × R × R => y.2.2) h
    change X 0 1 = 0 at h01
    change X 1 0 = 0 at h10
    change X 0 0 - X 1 1 = 0 at hdiag
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, h01, h10, sub_eq_zero.mp hdiag]
  · intro h
    conv_lhs => rw [h]
    simp [coords, Matrix.scalar_apply]

lemma residue_scalar (r : PadicInt p) :
    residue (Matrix.scalar (Fin 2) r) = Matrix.scalar (Fin 2) (PadicInt.toZMod r) := by
  ext i j
  by_cases hij : i = j <;> simp [residue, RingHom.mapMatrix_apply, Matrix.scalar_apply,
    hij]

set_option maxHeartbeats 800000 in
lemma project_kernel (hn : 0 < n) :
    (congruence p (n+1)).comap (congruence p n).subtype ⊔
      Subgroup.center (congruence p n) = (project (p := p) hn).ker := by
  let K := (congruence p (n+1)).comap (congruence p n).subtype
  let C := Subgroup.center (congruence p n)
  change K ⊔ C = _
  apply le_antisymm
  · apply sup_le
    · intro a ha
      change coords (ZMod p) (residue (coeff a)) = 0
      rw [(level_succ a).mp ha, map_zero]
    · intro a ha
      obtain ⟨r, hr⟩ := (central_coeff hn a).mp ha
      change coords (ZMod p) (residue (coeff a)) = 0
      rw [← hr, residue_scalar]
      simp [coords, Matrix.scalar_apply]
  · intro a ha
    change coords (ZMod p) (residue (coeff a)) = 0 at ha
    let r := coeff a 1 1
    let c := elem hn (Matrix.scalar (Fin 2) r)
    have hc : c ∈ C := (central_coeff hn c).mpr ⟨r, (coeff_elem hn _).symm⟩
    have he : layer hn a = layer hn c := by
      change residue (coeff a) = residue (coeff (elem hn _))
      rw [coeff_elem, residue_scalar]
      exact (coords_zero_iff _).mp ha
    have hd : a / c ∈ K := by
      apply (level_succ (a/c)).mpr
      change layer hn (a/c) = 1
      rw [map_div, he, div_self']
    have hmem := (K ⊔ C).mul_mem (show a/c ∈ K ⊔ C from (le_sup_left : K ≤ K ⊔ C) hd)
      (show c ∈ K ⊔ C from (le_sup_right : C ≤ K ⊔ C) hc)
    simpa using hmem

lemma central_matrix (hn : 0 < n) (a : congruence p n) :
    a ∈ Subgroup.center (congruence p n) ↔ matVal a ∈ Set.range (Matrix.scalar (Fin 2)) := by
  constructor
  · intro ha
    obtain ⟨r, hr⟩ := (central_coeff hn a).mp ha
    refine ⟨1 + (p : PadicInt p)^n * r, ?_⟩
    rw [expand a, ← hr]
    ext i j
    by_cases h : i = j <;> simp [shape, Matrix.scalar_apply, h]
  · rintro ⟨r, hr⟩
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    apply Units.ext
    change matVal b * matVal a = matVal a * matVal b
    rw [← hr]
    exact (Matrix.scalar_commute r (fun y => mul_comm r y) (matVal b)).symm

end CongruenceIndex

open CongruenceIndex OMA.S_mo_321490

theorem OMA.solution : type_of% @OMA.S_mo_321490.main := by
  intro p hp n hn
  let K := (congruence p (n+1)).comap (congruence p n).subtype
  let C := Subgroup.center (congruence p n)
  let q := QuotientGroup.mk' C
  have hle : congruence p (n+1) ≤ congruence p n := by
    intro u hu
    obtain ⟨X, hX⟩ := (mem_level u).mp hu
    exact (mem_level u).mpr ⟨(p : PadicInt p) • X, by simpa [shape, pow_succ, smul_smul] using hX⟩
  refine ⟨hle, ?_, ?_⟩
  · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    ext a
    exact (central_matrix hn ((Subgroup.inclusion hle) a)).trans
      (central_matrix (Nat.succ_pos n) a).symm
  rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  change (K.map q).index = p^3
  rw [← (K.map q).index_comap_of_surjective (QuotientGroup.mk'_surjective C),
    Subgroup.comap_map_eq, QuotientGroup.ker_mk', project_kernel hn, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (project_surjective hn), Subgroup.card_top]
  simp [Nat.card_eq_fintype_card, pow_succ, mul_assoc]
