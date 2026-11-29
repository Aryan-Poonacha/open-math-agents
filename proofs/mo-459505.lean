import OMAStatements.S_mo_459505

namespace HierarchyExample

abbrev I := Fin 27
abbrev V := I → ℂ
abbrev G := V ≃ₗ[ℂ] V

def sg (b : Bool) (v : ℂ) := if b then -v else v

def SignedOver (g : G) (p : I → I) : Prop :=
  ∀ i, ∃ b : Bool, ∀ v : V, g v i = sg b (v (p i))

lemma over_mul {g h : G} {p q : I → I} (hg : SignedOver g p) (hh : SignedOver h q) :
    SignedOver (g*h) (fun i => q (p i)) := by
  intro i
  obtain ⟨b,hb⟩ := hg i
  obtain ⟨c,hc⟩ := hh (p i)
  refine ⟨b.xor c,fun v => ?_⟩
  change g (h v) i = _
  rw [hb,hc]
  cases b <;> cases c <;> simp [sg]

lemma over_inv {g : G} {p q : I → I} (hg : SignedOver g p) (hinv : ∀ i, p (q i) = i) :
    SignedOver g⁻¹ q := by
  intro i
  obtain ⟨b,hb⟩ := hg (q i)
  refine ⟨b,fun v => ?_⟩
  have eq := hb (g.symm v)
  rw [g.apply_symm_apply,hinv] at eq
  change g.symm v i = _
  cases b <;> simp [sg] at eq ⊢ <;> grind

lemma over_conj {g h : G} {p q s : I → I} (hg : SignedOver g p) (hh : SignedOver h s)
    (inv : ∀ i, p (q i) = i) :
    SignedOver (g*h*g⁻¹) (fun i => q (s (p i))) :=
  over_mul (over_mul hg hh) (over_inv hg inv)

lemma unique_index {g : G} {p q : I → I} (hp : SignedOver g p) (hq : SignedOver g q) (i : I) :
    p i = q i := by
  by_contra h
  obtain ⟨b,hb⟩ := hp i
  obtain ⟨c,hc⟩ := hq i
  have eq := (hb (Pi.single (p i) 1)).symm.trans (hc _)
  cases b <;> cases c <;> simp [sg,Ne.symm h] at eq

def H : Subgroup G where
  carrier := {g | ∃ a : I, SignedOver g (fun i => i+a)}
  one_mem' := ⟨0,fun i => ⟨false,fun v => by simp [sg]⟩⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by simpa only [add_assoc] using over_mul ha hb⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    exact ⟨-a,over_inv ha (fun i => by change i + -a + a = i; abel)⟩

lemma finiteH : Finite H := by
  classical
  have pick (g : H) : ∃ a : I, ∃ s : I → Bool, ∀ v : V, ∀ i, g.val v i = sg (s i) (v (i+a)) := by
    obtain ⟨a,ha⟩ := g.property
    choose s hs using (show ∀ i, ∃ b, ∀ v : V, g.val v i = sg b (v (i+a)) from ha)
    exact ⟨a,s,fun v i => hs i v⟩
  choose a s hs using pick
  let code (g : H) := (a g,s g)
  apply Finite.of_injective code
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  funext i
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  change a g = a h at he₁
  change s g = s h at he₂
  rw [hs g v i,hs h v i,he₁,he₂]

def relabel (p : Equiv.Perm I) : G where
  toFun v i := v (p i)
  invFun v i := v (p.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rel_over (p : Equiv.Perm I) : SignedOver (relabel p) p :=
  fun i => ⟨false,fun v => rfl⟩

def shift (a : I) : Equiv.Perm I where
  toFun i := i+a
  invFun i := i-a
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

lemma shift_mem (a : I) : relabel (shift a) ∈ H := ⟨a,rel_over _⟩

noncomputable def flipAt (j : I) : G where
  toFun v i := if i = j then -v i else v i
  invFun v i := if i = j then -v i else v i
  left_inv v := by funext i; by_cases h : i=j <;> simp [h]
  right_inv v := by funext i; by_cases h : i=j <;> simp [h]
  map_add' v w := by funext i; by_cases h : i=j <;> simp [h,add_comm]
  map_smul' c v := by funext i; by_cases h : i=j <;> simp [h]

lemma flip_mem (j : I) : flipAt j ∈ H := by
  refine ⟨0,fun i => ⟨decide (i=j),fun v => ?_⟩⟩
  by_cases h : i=j <;> simp [flipAt,h,sg]

lemma irreducibleH (W : Submodule ℂ V)
    (stable : ∀ h ∈ H, ∀ v ∈ W, h v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hdiff := W.sub_mem hv (stable _ (flip_mem j) v hv)
  have hcoord : Pi.single j (1:ℂ) ∈ W := by
    have hscaled := W.smul_mem ((2*v j)⁻¹) hdiff
    convert hscaled using 1
    funext i
    by_cases e : i=j
    · subst i
      simp [flipAt,sub_neg_eq_add,← two_mul]
      field_simp
    · simp [flipAt,e]
  have hall (i : I) : Pi.single i (1:ℂ) ∈ W := by
    have h := stable _ (shift_mem (j-i)) _ hcoord
    convert h using 1
    funext m
    change (Pi.single i (1:ℂ) : V) m = (Pi.single j (1:ℂ) : V) (m+(j-i))
    by_cases e : m = i
    · subst m; simp
    · have ne : m+(j-i) ≠ j := fun eq => e (by apply add_right_cancel (b := j); calc m+j = m+(j-i)+i := by abel
                                                                        _ = i+j := by rw [eq,add_comm])
      simp [e,ne]
  apply top_unique
  rw [← (Pi.basisFun ℂ I).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simpa [Pi.basisFun_apply] using hall i

def forward (i : I) : I :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 21
  | 4 => 4
  | 5 => 17
  | 6 => 15
  | 7 => 7
  | 8 => 2
  | 9 => 9
  | 10 => 10
  | 11 => 14
  | 12 => 3
  | 13 => 13
  | 14 => 26
  | 15 => 24
  | 16 => 16
  | 17 => 11
  | 18 => 18
  | 19 => 19
  | 20 => 23
  | 21 => 12
  | 22 => 22
  | 23 => 8
  | 24 => 6
  | 25 => 25
  | _ => 20

def backward (i : I) : I :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | 3 => 12
  | 4 => 4
  | 5 => 2
  | 6 => 24
  | 7 => 7
  | 8 => 23
  | 9 => 9
  | 10 => 10
  | 11 => 17
  | 12 => 21
  | 13 => 13
  | 14 => 11
  | 15 => 6
  | 16 => 16
  | 17 => 5
  | 18 => 18
  | 19 => 19
  | 20 => 26
  | 21 => 3
  | 22 => 22
  | 23 => 20
  | 24 => 15
  | 25 => 25
  | _ => 14

def perm : Equiv.Perm I where
  toFun := forward
  invFun := backward
  left_inv := by decide
  right_inv := by decide

def act : G := relabel perm.symm

def q (a i : I) : I := perm (perm.symm i + a)
def qi (a i : I) : I := perm (perm.symm i - a)

lemma qi_q (a i : I) : qi a (q a i) = i := by simp [qi,q]
lemma q_qi (a i : I) : q a (qi a i) = i := by simp [qi,q]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma affine_table : ∀ (a i : I), qi a i = qi a 0 + i * (qi a 1 - qi a 0) := by decide

lemma pos : act ∈ OMA.S_mo_459505.level H 2 := by
  intro h hh
  obtain ⟨a,ha⟩ := hh
  have hq : SignedOver (act*h*act⁻¹) (q a) :=
    over_conj (rel_over perm.symm) ha perm.symm_apply_apply
  intro h' hh'
  obtain ⟨b,hb⟩ := hh'
  have hqq := over_conj hq hb (q_qi a)
  refine ⟨b * (qi a 1 - qi a 0),?_⟩
  have eq (i : I) : qi a (q a i + b) = i + b * (qi a 1 - qi a 0) := by
    calc
      _ = qi a (q a i) + b * (qi a 1 - qi a 0) := by
        rw [affine_table a (q a i + b), affine_table a (q a i)]
        exact (show ∀ w u v d : ZMod 27, w+(u+v)*d = w+u*d+v*d from fun w u v d => by ring) _ _ _ _
      _ = _ := by rw [qi_q]
  intro i
  obtain ⟨z,hz⟩ := hqq i
  refine ⟨z,fun v => ?_⟩
  change _ = sg z (v (i + b * (qi a 1 - qi a 0)))
  rw [← eq i]
  exact hz v

def r (i : I) := perm.symm (perm i + 1)
def ri (i : I) := perm.symm (perm i - 1)
lemma r_ri (i : I) : r (ri i) = i := by simp [r,ri]

lemma neg : act⁻¹ ∉ OMA.S_mo_459505.level H 2 := by
  intro hbad
  let s := relabel (shift 1)
  have h₁ := hbad s (shift_mem 1)
  have h₂ := h₁ s (shift_mem 1)
  obtain ⟨a,ha⟩ := h₂
  have ai : SignedOver act⁻¹ perm := over_inv (rel_over perm.symm) perm.symm_apply_apply
  have hr : SignedOver (act⁻¹*s*(act⁻¹)⁻¹) r :=
    over_conj ai (rel_over (shift 1)) perm.apply_symm_apply
  have hrr := over_conj hr (rel_over (shift 1)) r_ri
  have e₀ := unique_index hrr ha 0
  have e₁ := unique_index hrr ha 1
  change ri (r 0 + 1) = 0 + a at e₀
  change ri (r 1 + 1) = 1 + a at e₁
  rw [show ri (r 0 + 1) = 4 by decide,zero_add] at e₀
  rw [show ri (r 1 + 1) = 23 by decide,← e₀] at e₁
  exact (by decide : (23:I) ≠ 1+4) e₁

end HierarchyExample

open HierarchyExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459505.main) := by
  intro universal
  exact neg (universal 27 (by decide) H finiteH irreducibleH 2 act pos)

