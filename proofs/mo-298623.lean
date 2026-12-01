import OMAStatements.S_mo_298623

/-
Timm von Puttkamer's answer of 2018-05-12 gives the cocycle used below.
Only its Lean formalization is this submission's own. The two groups are
distinguished by an intrinsic common-neighbor condition on their squares.
-/
namespace OMA.SuzukiPair

private abbrev K := ZMod 2
private abbrev V := K × K × K × K × K × K

-- Coordinates in the polynomial basis 1,u,...,u⁵ modulo u⁶+u³+1.
-- B(x,y) represents x y⁴. The two pairs of scalar forms represent
-- the absolute traces of λ x y¹⁶ and λ x y⁴ for λ = u⁴ and u⁴+u⁵+u².
private def B (x y : V) : V :=
  ⟨x.1 * (y.1) + x.2.1 * (y.2.2.1) + x.2.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.2.1 * (y.2.2.2.1) + x.2.2.2.2.1 * (y.2.2.2.2.2) + x.2.2.2.2.2 * (y.2.1), x.1 * (y.2.2.2.2.1) + x.2.1 * (y.1) + x.2.2.1 * (y.2.2.1) + x.2.2.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.2.2.1 * (y.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.2.2.2), x.1 * (y.2.2.1 + y.2.2.2.2.2) + x.2.1 * (y.2.2.2.2.1) + x.2.2.1 * (y.1) + x.2.2.2.1 * (y.2.2.1) + x.2.2.2.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.2.1), x.1 * (y.2.2.2.1) + x.2.1 * (y.2.2.2.2.2) + x.2.2.1 * (y.2.1) + x.2.2.2.1 * (y.1 + y.2.2.2.1) + x.2.2.2.2.1 * (y.2.2.1 + y.2.2.2.2.2) + x.2.2.2.2.2 * (y.2.2.2.2.1), x.1 * (y.2.1 + y.2.2.2.2.1) + x.2.1 * (y.2.2.2.1) + x.2.2.1 * (y.2.2.2.2.2) + x.2.2.2.1 * (y.2.1) + x.2.2.2.2.1 * (y.1 + y.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.1 + y.2.2.2.2.2), x.1 * (y.2.2.1) + x.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.1 * (y.2.2.2.1) + x.2.2.2.1 * (y.2.2.2.2.2) + x.2.2.2.2.1 * (y.2.1) + x.2.2.2.2.2 * (y.1 + y.2.2.2.1)⟩

private def C (t : Bool) (x y : V) : K :=
  if t then
    x.1 * (y.2.1 + y.2.2.2.2.2) + x.2.1 * (y.2.1 + y.2.2.2.1 + y.2.2.2.2.1) + x.2.2.1 * (y.1 + y.2.2.1) + x.2.2.2.1 * (y.2.2.1 + y.2.2.2.2.1 + y.2.2.2.2.2) + x.2.2.2.2.1 * (y.1 + y.2.1 + y.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.2.1 + y.2.2.2.2.2)
  else
    x.1 * (y.2.2.2.2.2) + x.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.1 * (y.1) + x.2.2.2.1 * (y.2.2.1 + y.2.2.2.2.2) + x.2.2.2.2.1 * (y.2.1) + x.2.2.2.2.2 * (y.2.2.2.1)

private def D (t : Bool) (x y : V) : K :=
  if t then
    x.1 * (y.2.1 + y.2.2.1 + y.2.2.2.2.1 + y.2.2.2.2.2) + x.2.1 * (y.2.2.2.1 + y.2.2.2.2.1) + x.2.2.1 * (y.1 + y.2.2.2.2.2) + x.2.2.2.1 * (y.2.1 + y.2.2.1) + x.2.2.2.2.1 * (y.1 + y.2.1 + y.2.2.2.1 + y.2.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.1 + y.2.2.2.1 + y.2.2.2.2.2)
  else
    x.1 * (y.2.2.1 + y.2.2.2.2.2) + x.2.1 * (y.2.2.2.2.1) + x.2.2.1 * (y.1) + x.2.2.2.1 * (y.2.2.1) + x.2.2.2.2.1 * (y.2.1 + y.2.2.2.2.1) + x.2.2.2.2.2 * (y.2.2.2.1)

private lemma Vext {x y : V} (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 : x.2.2.1 = y.2.2.1) (h3 : x.2.2.2.1 = y.2.2.2.1) (h4 : x.2.2.2.2.1 = y.2.2.2.2.1) (h5 : x.2.2.2.2.2 = y.2.2.2.2.2) : x = y :=
  Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))))

private lemma twiceK (a : K) : a + a = 0 := by
  have h : ∀ b : K, b+b=0 := by decide
  exact h a

private lemma twiceV (a : V) : a + a = 0 := by
  apply Vext <;> apply twiceK

private lemma B_add_left (x y z : V) : B (x+y) z = B x z + B y z := by
  apply Vext <;> simp [B] <;> ring

private lemma B_add_right (x y z : V) : B x (y+z) = B x y + B x z := by
  apply Vext <;> simp [B] <;> ring

@[simp] private lemma B_zero_left (x : V) : B 0 x = 0 := by simp [B]
@[simp] private lemma B_zero_right (x : V) : B x 0 = 0 := by simp [B]

private lemma C_add_left (t : Bool) (x y z : V) : C t (x+y) z = C t x z + C t y z := by
  cases t <;> simp [C] <;> ring
private lemma C_add_right (t : Bool) (x y z : V) : C t x (y+z) = C t x y + C t x z := by
  cases t <;> simp [C] <;> ring
private lemma D_add_left (t : Bool) (x y z : V) : D t (x+y) z = D t x z + D t y z := by
  cases t <;> simp [D] <;> ring
private lemma D_add_right (t : Bool) (x y z : V) : D t x (y+z) = D t x y + D t x z := by
  cases t <;> simp [D] <;> ring
@[simp] private lemma C_zero_left (t : Bool) (x : V) : C t 0 x = 0 := by cases t <;> simp [C]
@[simp] private lemma C_zero_right (t : Bool) (x : V) : C t x 0 = 0 := by cases t <;> simp [C]
@[simp] private lemma D_zero_left (t : Bool) (x : V) : D t 0 x = 0 := by cases t <;> simp [D]
@[simp] private lemma D_zero_right (t : Bool) (x : V) : D t x 0 = 0 := by cases t <;> simp [D]

set_option maxHeartbeats 8000000 in
private lemma mixed (t : Bool) (x y z : V) : C t (B x y) z = D t x (B y z) := by
  have h2 : (2 : K) = 0 := rfl
  cases t <;> simp [B,C,D] <;> ring_nf <;> simp only [h2, mul_zero, add_zero]

private structure Base where
  z : V
  v : V
  deriving DecidableEq, Fintype

private lemma Base.ext {x y : Base} (hz : x.z = y.z) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  congr

private instance : Mul Base := ⟨fun x y => ⟨x.z + y.z + B x.v y.v, x.v+y.v⟩⟩
private instance : One Base := ⟨⟨0,0⟩⟩
private instance : Inv Base := ⟨fun x => ⟨-(x.z+B x.v x.v), x.v⟩⟩

@[simp] private lemma base_z (x y : Base) : (x*y).z = x.z+y.z+B x.v y.v := rfl
@[simp] private lemma base_v (x y : Base) : (x*y).v = x.v+y.v := rfl
@[simp] private lemma one_z : (1 : Base).z = 0 := rfl
@[simp] private lemma one_v : (1 : Base).v = 0 := rfl

private instance : Group Base where
  mul_assoc x y z := by
    apply Base.ext <;> simp [B_add_left, B_add_right] <;> abel
  one_mul x := by apply Base.ext <;> simp
  mul_one x := by apply Base.ext <;> simp
  inv_mul_cancel x := by
    apply Base.ext
    · change -(x.z + B x.v x.v) + x.z + B x.v x.v = 0
      abel
    · exact twiceV _

private def coc (t : Bool) (x y : Base) : K := C t x.z y.v + D t x.v y.z

private lemma coc_assoc (t : Bool) (x y z : Base) :
    coc t x y + coc t (x*y) z = coc t y z + coc t x (y*z) := by
  simp only [coc, base_z, base_v, C_add_left, C_add_right, D_add_left,
    D_add_right, mixed]
  abel

private structure Lift (t : Bool) where
  a : K
  g : Base
  deriving DecidableEq, Fintype

private lemma Lift.ext {t} {x y : Lift t} (ha : x.a = y.a) (hg : x.g = y.g) : x = y := by
  cases x
  cases y
  congr

private instance {t} : Mul (Lift t) := ⟨fun x y => ⟨x.a+y.a+coc t x.g y.g, x.g*y.g⟩⟩
private instance {t} : One (Lift t) := ⟨⟨0,1⟩⟩
private instance {t} : Inv (Lift t) := ⟨fun x => ⟨-(x.a+coc t x.g⁻¹ x.g),x.g⁻¹⟩⟩

@[simp] private lemma lift_a {t} (x y : Lift t) : (x*y).a = x.a+y.a+coc t x.g y.g := rfl
@[simp] private lemma lift_g {t} (x y : Lift t) : (x*y).g = x.g*y.g := rfl
@[simp] private lemma lift_one_a {t} : (1 : Lift t).a = 0 := rfl
@[simp] private lemma lift_one_g {t} : (1 : Lift t).g = 1 := rfl

private instance {t} : Group (Lift t) where
  mul_assoc x y z := by
    apply Lift.ext
    · change (x.a+y.a+coc t x.g y.g)+z.a+coc t (x.g*y.g) z.g =
        x.a+(y.a+z.a+coc t y.g z.g)+coc t x.g (y.g*z.g)
      have h := coc_assoc t x.g y.g z.g
      linear_combination h
    · exact mul_assoc _ _ _
  one_mul x := by apply Lift.ext <;> simp [coc]
  mul_one x := by apply Lift.ext <;> simp [coc]
  inv_mul_cancel x := by
    apply Lift.ext
    · change -(x.a + coc t x.g⁻¹ x.g) + x.a + coc t x.g⁻¹ x.g = 0
      abel
    · exact inv_mul_cancel _

private def proj (t : Bool) : Lift t →* Base where
  toFun := Lift.g
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma proj_surj (t : Bool) : Function.Surjective (proj t) := fun x => ⟨⟨0,x⟩,rfl⟩

private def e0 : V := ⟨1,0,0,0,0,0⟩
private def e1 : V := ⟨0,1,0,0,0,0⟩

private def unpack (n : Nat) : V :=
  ⟨((n/1 : Nat) : K), ((n/2 : Nat) : K), ((n/4 : Nat) : K), ((n/8 : Nat) : K), ((n/16 : Nat) : K), ((n/32 : Nat) : K)⟩

private def pack (x : V) : Nat := 1*x.1.val + 2*x.2.1.val + 4*x.2.2.1.val + 8*x.2.2.2.1.val + 16*x.2.2.2.2.1.val + 32*x.2.2.2.2.2.val

private lemma pack_spec : ∀ x : V, pack x < 64 ∧ unpack (pack x) = x := by decide

private instance decAllV (p : V → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ i : Fin 64, p (unpack i.val)) ⟨fun h x => by
    have hx := h ⟨pack x,(pack_spec x).1⟩
    simpa only [(pack_spec x).2] using hx, fun h i => h _⟩

set_option maxRecDepth 12000 in
private lemma B_diag : ∀ x : V, B x x = 0 ↔ x = 0 := by decide
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 400 in
set_option synthInstance.maxHeartbeats 100000 in
private lemma B_rad : ∀ x : V, B e0 x = B x e0 → B e1 x = B x e1 → x = 0 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma CD_rad : ∀ (t : Bool) (x : V),
    (∀ y : V, C t x y = D t y x) → x = 0 := by decide

private def Compat (t : Bool) (v w : V) : Prop :=
  C t (B v v) w = D t w (B v v) ∧ C t (B w w) v = D t v (B w w)

private instance (t : Bool) (v w : V) : Decidable (Compat t v w) := by unfold Compat; infer_instance

private lemma base_comm (x y : Base) : x*y = y*x ↔ B x.v y.v = B y.v x.v := by
  constructor
  · intro h
    have hz := congrArg Base.z h
    simp only [base_z] at hz
    rwa [add_comm y.z x.z, add_right_inj] at hz
  · intro h
    apply Base.ext <;> simp [h, add_comm x.z y.z, add_comm x.v y.v]

private lemma base_center (x : Base) : x ∈ Subgroup.center Base ↔ x.v = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    exact B_rad x.v ((base_comm ⟨0,e0⟩ x).mp (h _)) ((base_comm ⟨0,e1⟩ x).mp (h _))
  · intro h y
    apply (base_comm _ _).mpr
    simp [h]

private lemma base_sq (x : Base) : x*x = ⟨B x.v x.v,0⟩ := by
  apply Base.ext <;> simp [twiceV]

private lemma sq_one (x : Base) : x*x = 1 ↔ x.v = 0 := by
  rw [base_sq]
  constructor
  · intro h
    exact (B_diag _).mp (congrArg Base.z h)
  · intro h
    apply Base.ext <;> simp [h]

private lemma at_zero_comm {t} (x y : Lift t) (h : x.g.v = 0) :
    x*y = y*x ↔ C t x.g.z y.g.v = D t y.g.v x.g.z := by
  constructor
  · intro eq
    have ha := congrArg Lift.a eq
    simpa only [lift_a,coc,h,D_zero_left,C_zero_right,zero_add,add_zero,
      add_comm y.a x.a,add_right_inj] using ha
  · intro eq
    apply Lift.ext
    · simp [coc,h,eq,add_comm x.a y.a]
    · apply (base_comm _ _).mpr
      simp [h]

private lemma lift_center {t} (x : Lift t) : x ∈ Subgroup.center (Lift t) ↔ x.g = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hg : x.g ∈ Subgroup.center Base := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      exact congrArg Lift.g (h ⟨0,y⟩)
    have hv := (base_center x.g).mp hg
    have hz := CD_rad t x.g.z (fun y => (at_zero_comm x ⟨0,⟨0,y⟩⟩ hv).mp (h _).symm)
    exact Base.ext hz hv
  · intro h y
    apply Eq.symm
    apply (at_zero_comm _ _ (by simp [h])).mpr
    simp [h]

private lemma lift_ker (t : Bool) : Subgroup.center (Lift t) = (proj t).ker := by
  ext x
  exact lift_center x

private lemma quotient_equiv (t : Bool) : Nonempty ((Lift t ⧸ Subgroup.center (Lift t)) ≃* Base) := by
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (lift_ker t)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (proj_surj t))⟩

private lemma card_center_L (t : Bool) : Nat.card (Subgroup.center (Lift t)) = 2 := by
  let e : Subgroup.center (Lift t) ≃ K := {
    toFun := fun x => x.val.a
    invFun := fun a => ⟨⟨a,1⟩, (lift_center _).mpr rfl⟩
    left_inv := fun x => Subtype.ext (Lift.ext rfl ((lift_center _).mp x.property).symm)
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod 2)

private lemma card_V : Nat.card V = 64 := by
  simp [V,K]

private lemma card_center_B : Nat.card (Subgroup.center Base) = 64 := by
  let e : Subgroup.center Base ≃ V := {
    toFun := fun x => x.val.z
    invFun := fun z => ⟨⟨z,0⟩, (base_center _).mpr rfl⟩
    left_inv := fun x => Subtype.ext (Base.ext rfl ((base_center _).mp x.property).symm)
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans card_V

private lemma card_B : Nat.card Base = 4096 := by
  let e : Base ≃ V × V := ⟨fun x => (x.z,x.v),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,card_V]

private lemma card_L (t : Bool) : Nat.card (Lift t) = 8192 := by
  let e : Lift t ≃ K × Base := ⟨fun x => (x.a,x.g),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,card_B]
  change Nat.card (ZMod 2) * 4096 = 8192
  rw [Nat.card_zmod]

private def scaleZ (x : V) : V :=
  ⟨x.1 + x.2.1 + x.2.2.1 + x.2.2.2.2.1, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1, x.2.1 + x.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.2.1 + x.2.2.2.2.1, x.1 + x.2.1 + x.2.2.2.1 + x.2.2.2.2.2⟩

private def scaleIZ (x : V) : V :=
  ⟨x.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.2.2.2.1, x.2.1 + x.2.2.2.2.2, x.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.2, x.2.1 + x.2.2.2.1 + x.2.2.2.2.1, x.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2⟩

private def scaleV (x : V) : V :=
  ⟨x.1 + x.2.2.2.2.2, x.1 + x.2.1, x.2.1 + x.2.2.1, x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.2, x.2.2.2.1 + x.2.2.2.2.1, x.2.2.2.2.1 + x.2.2.2.2.2⟩

private def scaleIV (x : V) : V :=
  ⟨x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2⟩

private lemma scaleZ_add (x y : V) : scaleZ (x+y) = scaleZ x + scaleZ y := by
  apply Vext <;> simp [scaleZ] <;> abel
private lemma scaleV_add (x y : V) : scaleV (x+y) = scaleV x + scaleV y := by
  apply Vext <;> simp [scaleV] <;> abel

set_option maxHeartbeats 8000000 in
private lemma scaleB (x y : V) : scaleZ (B x y) = B (scaleV x) (scaleV y) := by
  have h2 : (2 : K) = 0 := rfl
  have h3 : (3 : K) = 1 := rfl
  apply Vext <;> simp [scaleZ,scaleV,B] <;> ring_nf <;>
    simp only [h2,h3,mul_zero,mul_one,add_zero,zero_add]

set_option synthInstance.maxSize 400 in
set_option synthInstance.maxHeartbeats 100000 in
private lemma scale_inverse : ∀ x : V,
    scaleIZ (scaleZ x) = x ∧ scaleZ (scaleIZ x) = x ∧
    scaleIV (scaleV x) = x ∧ scaleV (scaleIV x) = x := by decide

private def aut : MulAut Base where
  toFun x := ⟨scaleZ x.z,scaleV x.v⟩
  invFun x := ⟨scaleIZ x.z,scaleIV x.v⟩
  left_inv x := Base.ext (scale_inverse x.z).1 (scale_inverse x.v).2.2.1
  right_inv x := Base.ext (scale_inverse x.z).2.1 (scale_inverse x.v).2.2.2
  map_mul' x y := by
    apply Base.ext
    · exact (show scaleZ (x.z+y.z+B x.v y.v) = _ by rw [scaleZ_add,scaleZ_add,scaleB]; rfl)
    · exact scaleV_add _ _

private def cyclic := Subgroup.zpowers aut

-- Images of the first basis vector under successive powers of scaleZ.
private def orbit (i : Fin 63) : V := unpack (#[1, 51, 35, 54, 7, 11, 50, 16, 21, 49, 12, 57, 34, 5, 36, 61, 53, 27, 39, 33, 25, 8, 46, 60, 6, 56, 17, 38, 18, 58, 62, 41, 55, 52, 40, 4, 23, 30, 3, 28, 44, 19, 9, 29, 31, 48, 63, 26, 20, 2, 47, 15, 37, 14, 22, 45, 32, 42, 43, 24, 59, 13, 10][i.val]?.getD 0)

private lemma orbit_step : ∀ i : Fin 62, scaleZ (orbit i.castSucc) = orbit i.succ := by decide

set_option maxRecDepth 12000 in
private lemma orbit_covers : ∀ x : V, x ≠ 0 → ∃ i : Fin 63, orbit i = x := by decide

private lemma reach (i : Fin 63) :
    ∃ f : cyclic, (f : MulAut Base) (⟨e0,0⟩ : Base) = ⟨orbit i,0⟩ := by
  induction i using Fin.induction with
  | zero => exact ⟨1,rfl⟩
  | succ j ih =>
    obtain ⟨f,hf⟩ := ih
    let g : cyclic := ⟨aut, Subgroup.mem_zpowers _⟩
    refine ⟨g*f,?_⟩
    change aut ((f : MulAut Base) ⟨e0,0⟩) = _
    rw [hf]
    exact Base.ext (orbit_step j) rfl

private lemma inv_coord (x : Base) (h : orderOf x = 2) : x.v = 0 ∧ x.z ≠ 0 := by
  obtain ⟨hs,hn⟩ := orderOf_eq_prime_iff.mp h
  have hv := (sq_one x).mp (by simpa only [pow_two] using hs)
  exact ⟨hv, fun hz => hn (Base.ext hz hv)⟩

private lemma reach_inv (x : Base) (h : orderOf x = 2) :
    ∃ f : cyclic, (f : MulAut Base) (⟨e0,0⟩ : Base) = x := by
  obtain ⟨hv,hz⟩ := inv_coord x h
  obtain ⟨i,hi⟩ := orbit_covers x.z hz
  obtain ⟨f,hf⟩ := reach i
  exact ⟨f,hf.trans (Base.ext hi hv.symm)⟩

private lemma typeA : OMA.S_mo_298623.SuzukiTypeA Base := by
  refine ⟨IsPGroup.of_card (n := 12) card_B, ⟨⟨0,e0⟩,⟨0,e1⟩,?_⟩,
    ⟨⟨e0,0⟩,⟨e1,0⟩,?_,?_,?_⟩,⟨cyclic,?_,?_⟩,?_⟩
  · decide
  · decide
  · apply orderOf_eq_prime
    · rw [pow_two]; exact (sq_one _).mpr rfl
    · decide
  · apply orderOf_eq_prime
    · rw [pow_two]; exact (sq_one _).mpr rfl
    · decide
  · exact Group.isSolvable_of_comm fun a b => @mul_comm' cyclic _ (inferInstanceAs (IsMulCommutative (Subgroup.zpowers aut))) a b
  · intro x y hx hy
    obtain ⟨a,ha⟩ := reach_inv x hx
    obtain ⟨b,hb⟩ := reach_inv y hy
    refine ⟨b*a⁻¹,?_⟩
    change (b : MulAut Base) ((a : MulAut Base).symm x) = y
    rw [← ha, MulEquiv.symm_apply_apply, hb]
  · rw [card_B,card_center_B]
    norm_num

-- Multiplication by s³ on V and by s¹⁵ on the square coordinate.
-- The factors on each scalar trace multiply to s⁶³ = 1.
private def rotZ (x : V) : V :=
  ⟨x.2.1 + x.2.2.1, x.1 + x.2.2.1 + x.2.2.2.1, x.1 + x.2.1 + x.2.2.2.1 + x.2.2.2.2.1, x.2.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.2.2.2.2, x.1 + x.2.1⟩

private def rot (x : V) : V :=
  ⟨x.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.2.2, x.1 + x.2.1 + x.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.2, x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1⟩

private def unrot (x : V) : V :=
  ⟨x.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2, x.1 + x.2.2.1 + x.2.2.2.2.2, x.2.1 + x.2.2.2.1, x.2.1 + x.2.2.1 + x.2.2.2.2.2, x.2.2.1 + x.2.2.2.1, x.1 + x.2.2.2.1 + x.2.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
private lemma rotB (x y : V) : rotZ (B x y) = B (rot x) (rot y) := by
  have h2 : (2 : K) = 0 := rfl
  have h3 : (3 : K) = 1 := rfl
  have h4 : (4 : K) = 0 := rfl
  have h5 : (5 : K) = 1 := rfl
  have h6 : (6 : K) = 0 := rfl
  apply Vext <;> simp [rotZ,rot,B] <;> ring_nf <;>
    simp only [h2,h3,h4,h5,h6,mul_zero,mul_one,add_zero]

set_option maxHeartbeats 4000000 in
private lemma rotC (x y : V) : C false (rotZ x) (rot y) = C false x y := by
  have h2 : (2 : K) = 0 := rfl
  have h3 : (3 : K) = 1 := rfl
  have h4 : (4 : K) = 0 := rfl
  have h5 : (5 : K) = 1 := rfl
  simp [C,rotZ,rot]
  ring_nf
  simp only [h2,h3,h4,h5,mul_zero,mul_one,add_zero,zero_add]

set_option maxHeartbeats 4000000 in
private lemma rotD (x y : V) : D false (rot x) (rotZ y) = D false x y := by
  have h2 : (2 : K) = 0 := rfl
  have h3 : (3 : K) = 1 := rfl
  have h4 : (4 : K) = 0 := rfl
  have h6 : (6 : K) = 0 := rfl
  simp [D,rotZ,rot]
  ring_nf
  simp only [h2,h3,h4,h6,mul_zero,mul_one,add_zero,zero_add]

private lemma rot_inv : ∀ x : V, rot (unrot x) = x ∧ unrot (rot x) = x := by decide

private lemma rot_compat (x y : V) : Compat false (rot x) (rot y) ↔ Compat false x y := by
  simp only [Compat, ← rotB, rotC, rotD]

private def Good (x : V) : Prop :=
  ∀ y : V, ∃ z : V, z ≠ 0 ∧ Compat false x z ∧ Compat false y z

private lemma good_rot (x : V) (h : Good x) : Good (rot x) := by
  intro y
  obtain ⟨z,hz,hx,hy⟩ := h (unrot y)
  refine ⟨rot z,?_,(rot_compat x z).mpr hx,?_⟩
  · intro he
    apply hz
    rw [← (rot_inv z).2,he]
    rfl
  · simpa only [(rot_inv y).1] using (rot_compat (unrot y) z).mpr hy

-- The four orbits include the singleton zero orbit.
private def orbitRow : Nat → Array Nat
  | 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => #[1, 15, 28, 38, 61, 54, 22, 9, 62, 39, 50, 42, 48, 52, 8, 49, 59, 20, 23, 6, 34]
  | 2 => #[3, 17, 36, 35, 14, 19, 58, 27, 11, 32, 31, 55, 25, 21, 24, 26, 4, 60, 57, 10, 47]
  | 3 => #[5, 51, 37, 44, 18, 53, 7, 45, 29, 41, 33, 16, 43, 63, 40, 46, 12, 13, 2, 30, 56]
  | _ => #[]

private def point (i : Fin 4) (j : Fin 21) : V := unpack ((orbitRow i.val)[j.val]?.getD 0)

private lemma point_step : ∀ (i : Fin 4) (j : Fin 20), rot (point i j.castSucc) = point i j.succ := by decide

set_option maxRecDepth 12000 in
private lemma point_cover : ∀ x : V, ∃ (i : Fin 4) (j : Fin 21), point i j = x := by decide

-- Each entry specifies a common nonzero neighbor for its orbit representative
-- and the vector indexed by the column. The kernel checks these conditions.
private def choices : Nat → Array Nat
  | 0 => #[1, 1, 2, 3, 4, 3, 3, 7, 1, 1, 3, 2, 3, 7, 14, 3, 1, 1, 2, 5, 4, 5, 5, 10, 1, 1, 8, 3, 4, 2, 3, 2, 4, 3, 3, 15, 1, 1, 2, 3, 4, 6, 6, 9, 4, 2, 1, 1, 6, 4, 5, 9, 1, 1, 2, 5, 7, 2, 7, 2, 7, 4, 1, 1]
  | 1 => #[1, 1, 9, 9, 8, 16, 16, 8, 1, 1, 9, 9, 8, 17, 36, 8, 1, 1, 8, 8, 16, 8, 8, 37, 1, 1, 8, 8, 17, 8, 8, 25, 9, 25, 9, 16, 1, 1, 36, 16, 24, 9, 25, 9, 24, 25, 1, 1, 24, 9, 17, 9, 1, 1, 52, 16, 9, 47, 9, 62, 46, 46, 1, 1]
  | 2 => #[3, 9, 9, 3, 12, 3, 3, 10, 9, 3, 3, 9, 3, 10, 36, 3, 5, 34, 34, 5, 10, 5, 5, 10, 3, 6, 15, 3, 24, 3, 3, 6, 9, 3, 3, 15, 3, 12, 12, 3, 5, 6, 6, 9, 6, 5, 27, 6, 6, 9, 5, 9, 24, 12, 6, 5, 9, 6, 9, 5, 10, 30, 5, 6]
  | 3 => #[3, 16, 16, 3, 16, 3, 3, 55, 19, 3, 3, 22, 3, 22, 36, 3, 5, 16, 16, 5, 16, 5, 5, 33, 3, 6, 21, 3, 45, 3, 3, 6, 36, 3, 3, 16, 3, 21, 19, 3, 5, 6, 6, 36, 6, 5, 19, 6, 6, 45, 5, 16, 22, 19, 6, 5, 33, 6, 21, 5, 59, 19, 5, 6]
  | _ => #[]

private def witness (i : Fin 4) (j : Fin 64) : V := unpack ((choices i.val)[j.val]?.getD 0)

private def cert (i : Fin 4) (j : Fin 64) : Prop :=
  witness i j ≠ 0 ∧ Compat false (point i 0) (witness i j) ∧ Compat false (unpack j) (witness i j)

private instance (i : Fin 4) (j : Fin 64) : Decidable (cert i j) := by unfold cert; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma certs : ∀ i j, cert i j := by
  intro i
  fin_cases i <;> decide

private lemma common_vector (x : V) : Good x := by
  obtain ⟨i,j,rfl⟩ := point_cover x
  induction j using Fin.induction with
  | zero =>
    intro y
    let k : Fin 64 := ⟨pack y,(pack_spec y).1⟩
    obtain ⟨hz,hx,hy⟩ := certs i k
    exact ⟨witness i k,hz,hx,(pack_spec y).2 ▸ hy⟩
  | succ j ih =>
    rw [← point_step]
    exact good_rot _ ih

private def badX : V := ⟨1, 0, 0, 0, 0, 0⟩
private def badY : V := ⟨0, 1, 1, 1, 1, 0⟩

set_option maxRecDepth 12000 in
private lemma no_common : ∀ z : V, z ≠ 0 → Compat true badX z → Compat true badY z → False := by decide

private lemma lift_sq_one {t} (x : Lift t) : x*x = 1 ↔ x.g.v = 0 := by
  constructor
  · intro h
    exact (sq_one x.g).mp (congrArg Lift.g h)
  · intro h
    apply Lift.ext
    · simp [coc,h,twiceK]
    · exact (sq_one _).mpr h

private lemma sq_comm {t} (x y : Lift t) :
    (x*x)*y = y*(x*x) ↔ C t (B x.g.v x.g.v) y.g.v = D t y.g.v (B x.g.v x.g.v) := by
  have h := at_zero_comm (x*x) y (by simp [twiceV])
  simpa only [lift_g,base_sq] using h

private def Related {G : Type} [Group G] (x y : G) : Prop :=
  (x*x)*y = y*(x*x) ∧ (y*y)*x = x*(y*y)

private lemma related_iff {t} (x y : Lift t) : Related x y ↔ Compat t x.g.v y.g.v :=
  and_congr (sq_comm x y) (sq_comm y x)

private def Common (G : Type) [Group G] : Prop :=
  ∀ x y : G, ∃ z : G, z*z ≠ 1 ∧ Related x z ∧ Related y z

private lemma map_common {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : Common G) :
    Common H := by
  intro x y
  obtain ⟨z, hz, ⟨hx₁,hx₂⟩, ⟨hy₁,hy₂⟩⟩ := h (e.symm x) (e.symm y)
  refine ⟨e z, ?_, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · simpa only [← map_mul, ← e.map_one, e.injective.ne_iff] using hz
  · simpa only [map_mul,e.apply_symm_apply] using congrArg e hx₁
  · simpa only [map_mul,e.apply_symm_apply] using congrArg e hx₂
  · simpa only [map_mul,e.apply_symm_apply] using congrArg e hy₁
  · simpa only [map_mul,e.apply_symm_apply] using congrArg e hy₂

private lemma noniso : ¬ Nonempty (Lift false ≃* Lift true) := by
  rintro ⟨e⟩
  have good : Common (Lift false) := by
    intro x y
    obtain ⟨z,hz,hx,hy⟩ := common_vector x.g.v y.g.v
    let a : Lift false := ⟨0,⟨0,z⟩⟩
    exact ⟨a,fun h => hz ((lift_sq_one a).mp h), (related_iff x a).mpr hx, (related_iff y a).mpr hy⟩
  let x : Lift true := ⟨0,⟨0,badX⟩⟩
  let y : Lift true := ⟨0,⟨0,badY⟩⟩
  obtain ⟨z,hz,hx,hy⟩ := map_common e good x y
  exact no_common z.g.v (fun h => hz ((lift_sq_one _).mpr h))
    ((related_iff x z).mp hx) ((related_iff y z).mp hy)

end OMA.SuzukiPair

open OMA.SuzukiPair in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro h
  exact noniso (h Base (Lift false) (Lift true) typeA
    (IsPGroup.of_card (n := 13) (card_L false)) (IsPGroup.of_card (n := 13) (card_L true))
    (card_center_L false) (card_center_L true) (quotient_equiv false) (quotient_equiv true))
