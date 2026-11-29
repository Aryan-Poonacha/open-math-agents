import OMAStatements.S_mo_303732

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_303732.main := by
  classical
  intro p _ hp ω hw
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hw.pow_eq_one
  have χ1 : χ 1 = ω := by
    simpa using AddChar.zmodChar_apply' hw.pow_eq_one 1
  have wn : ω ≠ 1 := hw.ne_one (by omega)
  have nz : ω ≠ 0 := hw.ne_zero (by omega)
  have cn (x : ZMod p) : χ x ≠ 0 := pow_ne_zero _ nz
  have tot : ∑ x : ZMod p, (χ x)⁻¹ = 0 := by
    simp_rw [← χ.inv_apply']
    apply AddChar.sum_eq_zero_of_ne_one
    apply inv_ne_one.mpr
    intro h
    exact wn (by rw [← χ1,h]; rfl)
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let rest := (univ : Finset (ZMod p)).erase 0
  let H := (univ : Finset (ZMod p)).image (fun x => (x,(0 : ZMod p)))
  let L (c : ZMod p) := rest.image (fun y => (c-y,y))
  let S := H ∪ L 0 ∪ L 1
  let w (s : ZMod p × ZMod p) : ℂ :=
    ((if s.1+s.2=0 then 1 else 0) - (if s.1+s.2=1 then ω else 0) +
      (if s.2=0 then ω-1 else 0)) / χ s.1
  refine ⟨S,w,?_,?_,?_,?_,?_,?_⟩
  · have ch : H.card ≤ p := (card_image_le.trans (by simp [ZMod.card]))
    have cl (c : ZMod p) : (L c).card ≤ p-1 := card_image_le.trans (by simp [rest,card_erase_of_mem,ZMod.card])
    have h1 := @card_union_le _ _ H (L 0)
    have h2 := @card_union_le _ _ (H ∪ L 0) (L 1)
    dsimp only [S]
    have := cl 0
    have := cl 1
    omega
  · rintro ⟨x,y⟩ hs
    have hy : y ≠ 0 := by
      rintro rfl
      exact hs (by simp [S,H])
    have avoid (c : ZMod p) (hc : c = 0 ∨ c = 1) : x+y ≠ c := by
      intro e
      have mem : (x,y) ∈ L c := mem_image.mpr ⟨y,by simp [rest,hy], by ext <;> simp <;> linear_combination -e⟩
      rcases hc with rfl|rfl <;> exact hs (by simp [S,mem])
    simp [w,hy,avoid 0 (Or.inl rfl),avoid 1 (Or.inr rfl)]
  · intro y
    have r (x : ZMod p) : w (x,y) =
        (if x = -y then (χ x)⁻¹ else 0) -
        (if x = 1-y then ω / χ x else 0) +
        (if y=0 then (ω-1) * (χ x)⁻¹ else 0) := by
      simp only [w, add_eq_zero_iff_eq_neg, ← eq_sub_iff_add_eq, add_div,sub_div,ite_div,
        zero_div,one_div, div_eq_mul_inv, zero_sub, add_mul,sub_mul,ite_mul,one_mul,zero_mul]
    simp_rw [r]
    rw [sum_add_distrib,sum_sub_distrib]
    have hc : χ (1-y) = ω * χ (-y) := by rw [sub_eq_add_neg,χ.map_add_eq_mul,χ1]
    by_cases hy : y=0 <;> simp [hy, ← mul_sum, tot, hc, χ1, nz, cn, div_eq_mul_inv, mul_comm, mul_left_comm]
  · intro x
    have col (y : ZMod p) (c : ZMod p) : x+y=c ↔ y=c-x := by constructor <;> intro e <;> linear_combination e
    simp only [w,col, ← sum_div, sum_add_distrib, sum_sub_distrib]
    simp
  · intro b
    have diag (x c : ZMod p) : x+(x+b)=c ↔ x=(c-b)/2 := by
      rw [eq_div_iff two]
      constructor <;> intro e <;> linear_combination e
    have d (x : ZMod p) : ω ^ x.val * w (x,x+b) =
        (if x=(0-b)/2 then 1 else 0) - (if x=(1-b)/2 then ω else 0) +
        (if x = -b then ω-1 else 0) := by
      change χ x * (_ / χ x) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (cn x)]
      simp [diag,add_eq_zero_iff_eq_neg]
    simp_rw [d]
    rw [sum_add_distrib,sum_sub_distrib]
    simp
  · intro a b u v h
    have horiz (x : ZMod p) : w (x,0) ≠ 0 := by
      by_cases h0 : x=0 <;> by_cases h1 : x=1 <;> simp_all [w,sub_ne_zero] <;> intro eq <;> ring_nf at eq <;> norm_num at eq
    by_cases hv : v=0
    · have hu : u ≠ 0 := h.resolve_right (not_not.mpr hv)
      refine ⟨-(a+b)/u, ?_⟩
      have ha : a + -(a+b)/u*u = -b := by field_simp; ring
      rw [ha,hv,mul_zero,add_zero]
      by_cases hb : b=0
      · simpa [hb] using horiz 0
      · simp [w,hb,cn]
    · refine ⟨-b/v, ?_⟩
      have h0 : b + -b/v*v = 0 := by field_simp; ring
      rw [h0]
      exact horiz _
