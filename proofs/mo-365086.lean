import OMAStatements.S_mo_365086

namespace OMA.S_mo_365086

variable (Q : Type) [Group Q]

private def shift : Q →* MulAut (Q → ℂˣ) where
  toFun q :=
    { toFun := fun z i => z (q⁻¹ * i)
      invFun := fun z i => z (q * i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext i; simp
      map_mul' := by intros; rfl }
  map_one' := by ext z i; simp
  map_mul' := by intro q r; ext z i; simp [mul_assoc]

private abbrev Monomial := SemidirectProduct (Q → ℂˣ) Q (shift Q)

private def act (g : Monomial Q) (v : Option Q → ℂ) : Option Q → ℂ
  | none => v none
  | some i => (g.left i : ℂ) * v (some (g.right⁻¹ * i))

private theorem act_one (v : Option Q → ℂ) : act Q 1 v = v := by
  funext i
  cases i <;> simp [act]

private theorem act_mul (g h : Monomial Q) (v : Option Q → ℂ) :
    act Q (g * h) v = act Q g (act Q h v) := by
  funext i
  cases i <;> simp [act, shift, mul_assoc]

private def rep : Monomial Q →* Aut (Option Q) where
  toFun g :=
    { toFun := act Q g
      invFun := act Q g⁻¹
      left_inv := by intro v; rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := by intro v; rw [← act_mul, mul_inv_cancel, act_one]
      map_add' := by intro v w; funext i; cases i <;> simp [act, mul_add]
      map_smul' := by intro a v; funext i; cases i <;> simp [act, mul_left_comm] }
  map_one' := by apply LinearEquiv.ext; exact act_one Q
  map_mul' := by intro g h; apply LinearEquiv.ext; exact act_mul Q g h

private theorem rep_inj : Function.Injective (rep Q) := by
  classical
  intro g h he
  have eqv (v : Option Q → ℂ) (i : Option Q) : act Q g v i = act Q h v i :=
    congrArg (fun e : Aut (Option Q) => e v i) he
  have hl : g.left = h.left := by
    funext i
    apply Units.ext
    simpa [act] using eqv (fun _ => 1) (some i)
  apply SemidirectProduct.ext hl
  by_contra hr
  have hne : h.right⁻¹ * g.right ≠ 1 := fun h => hr (eq_of_inv_mul_eq_one h).symm
  have hh := eqv (fun i => if i = some 1 then 1 else 0) (some g.right)
  simp [act, hne] at hh

private theorem diag_comm {I : Type} {x y : Aut I}
    (hx : actsDiagonally x) (hy : actsDiagonally y) : x * y = y * x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  apply LinearEquiv.ext
  intro v
  funext i
  change x (y v) i = y (x v) i
  rw [ha, hb, hb, ha]
  ring

private theorem weights [Fintype Q] :
    ∃ w : Option Q → Q → ℤ, ∀ (z : Q → ℂˣ) (v : Option Q → ℂ) (i : Option Q),
      rep Q (SemidirectProduct.inl z) v i =
        (∏ j : Q, ((z j ^ (w i j) : ℂˣ) : ℂ)) * v i := by
  classical
  refine ⟨fun i j => if i = some j then 1 else 0, ?_⟩
  intro z v i
  change act Q (SemidirectProduct.inl z) v i = _
  cases i with
  | none => simp [act]
  | some i => simp [act, apply_ite]

private theorem trivial_preimage {A : Subgroup Q} {P : Aut (Option Q)}
    (hd : ∀ g : Monomial Q, g.right ∈ A → actsDiagonally (P * rep Q g * P⁻¹)) :
    A = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro q hq
  change q = 1
  by_contra hn
  let z : Q → ℂˣ := fun i => if i = 1 then -1 else 1
  let s : Monomial Q := SemidirectProduct.inr q
  let d : Monomial Q := SemidirectProduct.inl z
  have hs := hd s hq
  have hd' := hd d A.one_mem
  have hcomm := diag_comm hs hd'
  have he : (MulAut.conj P) (rep Q (s*d)) = (MulAut.conj P) (rep Q (d*s)) := by
    simpa only [map_mul, MulAut.conj_apply] using hcomm
  have hg := rep_inj Q ((MulAut.conj P).injective he)
  have hc := congrArg (fun a : Monomial Q => (a.left q : ℂ)) hg
  change ((1 : ℂˣ) * z (q⁻¹ * q) : ℂˣ).val = (z q * (1 : ℂˣ) : ℂˣ).val at hc
  norm_num [z, hn] at hc

end OMA.S_mo_365086

open OMA.S_mo_365086 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365086.main) := by
  classical
  intro h
  obtain ⟨c, hc⟩ := h 1
  let Q := Multiplicative (ZMod (c + 2))
  let : NeZero (c + 2) := ⟨by omega⟩
  obtain ⟨A, _, _, hidx, P, hP⟩ :=
    hc (Option Q) Q (by simp) (Monomial Q) Q (rep Q)
      SemidirectProduct.inl SemidirectProduct.rightHom (rep_inj Q)
      SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
      SemidirectProduct.range_inl_eq_ker_rightHom (weights Q)
  rw [trivial_preimage Q hP, Subgroup.index_bot, Nat.card_eq_fintype_card] at hidx
  simp only [Q, Fintype.card_multiplicative, ZMod.card] at hidx
  omega
