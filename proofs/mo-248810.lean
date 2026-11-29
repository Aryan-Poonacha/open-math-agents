import OMAStatements.S_mo_248810
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace TwistExample

structure Grade where
  n : ℕ
  deriving DecidableEq

abbrev P := Equiv.Perm (Fin 3)

abbrev Arrow (a b : Grade) := {u : P // a=b ∧ (a.n ≠ 2 → u=1)}

instance cat : SmallCategory Grade where
  Hom := Arrow
  id a := ⟨1,rfl,fun _ => rfl⟩
  comp f g := ⟨f.val*g.val,f.property.1.trans g.property.1,fun h => by
    rw [f.property.2 h,g.property.2 (f.property.1 ▸ h), one_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

def val {a b : Grade} (f : a ⟶ b) : P := f.val

theorem ends {a b : Grade} (f : a ⟶ b) : a=b := f.property.1

theorem trivial {a b : Grade} (ha : a.n ≠ 2) (f g : a ⟶ b) : f=g :=
  Subtype.ext ((f.property.2 ha).trans (g.property.2 ha).symm)

theorem val_id (a : Grade) : val (𝟙 a) = 1 := rfl

theorem val_comp {a b c : Grade} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val f*val g := rfl

def obj (a b : Grade) : Grade := ⟨a.n + b.n⟩

def pick (i j : ℕ) (u v : P) : P := if i=0 then v else if j=0 then u else 1

def tens {a a' b b' : Grade} (f : a ⟶ a') (g : b ⟶ b') : obj a b ⟶ obj a' b' :=
  ⟨pick a.n b.n (val f) (val g), by rw [ends f, ends g], fun h => by
    change a.n + b.n ≠ 2 at h
    unfold pick
    split_ifs with ha hb
    · exact g.property.2 (by omega)
    · exact f.property.2 (by omega)
    · rfl⟩

def unitIso {a b : Grade} (h : a=b) : a ≅ b where
  hom := ⟨1,h,fun _ => rfl⟩
  inv := ⟨1,h.symm,fun _ => rfl⟩
  hom_inv_id := Subtype.ext (one_mul _)
  inv_hom_id := Subtype.ext (one_mul _)

def unitG : Grade := ⟨0⟩

instance monStruct : MonoidalCategoryStruct Grade where
  tensorObj := obj
  whiskerLeft a {_ _} g := tens (𝟙 a) g
  whiskerRight f b := tens f (𝟙 b)
  tensorHom := tens
  tensorUnit := unitG
  associator a b c := unitIso (by cases a; cases b; cases c; simp [obj, Nat.add_assoc])
  leftUnitor a := unitIso (by cases a; simp [obj,unitG])
  rightUnitor a := unitIso (by cases a; rfl)

theorem vten {a b c d : Grade} (f : a ⟶ b) (g : c ⟶ d) :
    val (f ⊗ₘ g) = pick a.n c.n (val f) (val g) := rfl

theorem vl (a : Grade) {b c : Grade} (g : b ⟶ c) : val (a ◁ g) = pick a.n b.n 1 (val g) := rfl

theorem vr {a b : Grade} (f : a ⟶ b) (c : Grade) : val (f ▷ c) = pick a.n c.n (val f) 1 := rfl

theorem va (a b c : Grade) : val (α_ a b c).hom = 1 := rfl
theorem vai (a b c : Grade) : val (α_ a b c).inv = 1 := rfl
theorem vlu (a : Grade) : val (λ_ a).hom = 1 := rfl
theorem vru (a : Grade) : val (ρ_ a).hom = 1 := rfl
theorem degree_ten (a b : Grade) : (a ⊗ b).n = a.n+b.n := rfl
theorem degree_unit : (𝟙_ Grade).n=0 := rfl

theorem same {a b : Grade} {f g : a ⟶ b} (h : val f = val g) : f=g := Subtype.ext h

instance mon : MonoidalCategory Grade where
  tensorHom_def f g := by
    obtain rfl := ends f
    apply same
    simp only [vten, val_comp, vl, vr, pick]
    split_ifs <;> simp
  id_tensorHom_id a b := by apply same; simp [vten, val_id, pick]
  tensorHom_comp_tensorHom f g h k := by
    obtain rfl := ends f
    obtain rfl := ends g
    apply same
    simp only [val_comp, vten, pick]
    split_ifs <;> simp
  whiskerLeft_id a b := by apply same; simp [vl, val_id, pick]
  id_whiskerRight a b := by apply same; simp [vr, val_id, pick]
  associator_naturality f g h := by
    apply same
    simp only [val_comp, va, one_mul, mul_one, vten, degree_ten, pick, Nat.add_eq_zero_iff]
    split_ifs <;> simp_all
  leftUnitor_naturality f := by apply same; simp [val_comp, vlu, vl, pick, degree_unit]
  rightUnitor_naturality {a b} f := by
    apply same
    simp only [val_comp, vru, vr, degree_unit, pick, if_true, one_mul, mul_one]
    by_cases ha : a.n=0
    · simp [ha, val, f.property.2 (by omega)]
    · simp [ha]
  pentagon a b c d := by apply same; simp [val_comp, va, vr, vl, pick]
  triangle a b := by apply same; simp [val_comp, va, vlu, vru, vr, vl, pick]

def cycle : P := Equiv.swap 0 1 * Equiv.swap 1 2
def tau : P := Equiv.swap 0 1
def oneG : Grade := ⟨1⟩

def halfIso (u : Grade) : oneG ⊗ u ≅ u ⊗ oneG where
  hom := ⟨if u.n = 1 then cycle else 1, by cases u with | mk n => change Grade.mk (1+n) = Grade.mk (n+1); rw [Nat.add_comm],
    fun h => by
      change 1+u.n ≠ 2 at h
      simp [show u.n ≠ 1 by omega]⟩
  inv := ⟨(if u.n = 1 then cycle else 1)⁻¹, by cases u with | mk n => change Grade.mk (n+1) = Grade.mk (1+n); rw [Nat.add_comm],
    fun h => by
      change u.n+1 ≠ 2 at h
      simp [show u.n ≠ 1 by omega]⟩
  hom_inv_id := Subtype.ext (mul_inv_cancel _)
  inv_hom_id := Subtype.ext (inv_mul_cancel _)

theorem vh (u : Grade) : val (halfIso u).hom = if u.n=1 then cycle else 1 := rfl

def central : Center Grade := ⟨oneG, {
  β := halfIso
  monoidal := fun u v => by
    by_cases h : (oneG ⊗ (u ⊗ v)).n=2
    · apply same
      simp only [vh, val_comp, va, vai, vr, vl, degree_ten, one_mul, mul_one]
      change 1 + (u.n+v.n) = 2 at h
      rcases (show (u.n=0 ∧ v.n=1) ∨ (u.n=1 ∧ v.n=0) by omega) with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
        simp [pick, hu, hv, oneG]
    · exact trivial h _ _
  naturality := fun {u v} f => by
    obtain rfl := ends f
    by_cases h : (oneG ⊗ u).n=2
    · change 1+u.n=2 at h
      have hu : u.n=1 := by omega
      apply same
      simp [val_comp, vl, vr, pick, hu, oneG]
    · exact trivial h _ _
}⟩

def testArrow : (central ⊗ central) ⟶ (central ⊗ central) where
  f := ⟨tau,rfl,fun h => (h rfl).elim⟩
  comm u := by
    by_cases hu : u.n=0
    · have he : u=unitG := by cases u; congr
      subst u
      apply same
      change tau * _ = _ * tau
      have hz : val (((central ⊗ central).2.β unitG).hom) = 1 := by
        change val ((Center.tensorObj central central).2.β unitG).hom = 1
        simp only [Center.tensorObj_snd_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        change 1 * (pick 1 1 1 (val (halfIso unitG).hom) * (1 *
          (pick 1 1 (val (halfIso unitG).hom) 1 * 1))) = 1
        simp [pick]
      change tau * val (((central ⊗ central).2.β unitG).hom) =
        val (((central ⊗ central).2.β unitG).hom) * tau
      calc
        _ = tau*1 := congrArg (fun p : P => tau*p) hz
        _ = 1*tau := by simp
        _ = _ := congrArg (fun p : P => p*tau) hz.symm
    · apply trivial
      change 1+1+u.n ≠ 2
      omega

theorem impossible (θ : 𝟭 (Center Grade) ≅ 𝟭 (Center Grade))
    (h : ∀ X Y : Center Grade, θ.hom.app (X ⊗ Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom) : False := by
  have hone : θ.hom.app central = 𝟙 central := by
    apply Center.ext
    apply trivial
    decide
  have hb := h central central
  rw [hone] at hb
  have hh := θ.hom.naturality testArrow
  change testArrow ≫ θ.hom.app (central ⊗ central) = θ.hom.app (central ⊗ central) ≫ testArrow at hh
  rw [hb] at hh
  have he := congrArg (fun f : central ⊗ central ⟶ central ⊗ central => val f.f) hh
  change tau * (cycle * cycle) = (cycle * cycle) * tau at he
  exact (by decide : tau * (cycle * cycle) ≠ (cycle * cycle) * tau) he

end TwistExample

theorem OMA.solution : type_of% @OMA.S_mo_248810.main := by
  intro h
  obtain ⟨θ,hθ⟩ := h TwistExample.Grade
  exact TwistExample.impossible θ hθ
