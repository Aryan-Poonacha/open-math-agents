import OMAStatements.S_mo_233454

namespace OMA.Mo233454

noncomputable def coord (t : ℝ) (z : ℂ) : ℝ := z.re + t*z.im

theorem generic (S : Finset ℂ) : ∃ t : ℝ, Set.InjOn (coord t) S := by
  classical
  let slope (p : ℂ × ℂ) := (p.2.re-p.1.re)/(p.1.im-p.2.im)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S ×ˢ S).image slope)
  refine ⟨t,fun x hx y hy he => ?_⟩
  by_cases h : x.im=y.im
  · apply Complex.ext _ h
    unfold coord at he
    rw [h] at he
    linarith
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    unfold coord at he
    linarith

noncomputable def shear (t M : ℝ) (hM : M ≠ 0) (q : Polynomial ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨coord t z/M, z.im + q.eval (coord t z)⟩
  invFun w :=
    let y := w.im-q.eval (M*w.re)
    ⟨M*w.re-t*y,y⟩
  left_inv z := by
    have h : M*(coord t z/M) = coord t z := by field_simp
    apply Complex.ext <;> dsimp only <;> rw [h] <;> simp [coord]
  right_inv w := by
    have h : coord t ⟨M*w.re-t*(w.im-q.eval (M*w.re)), w.im-q.eval (M*w.re)⟩ = M*w.re := by
      simp [coord]
    apply Complex.ext <;> dsimp only <;> rw [h] <;> field_simp <;> ring
  continuous_toFun := by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : ℂ => (coord t z/M, z.im + q.eval (coord t z)))
    unfold coord
    fun_prop
  continuous_invFun := by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun w : ℂ =>
      (M*w.re-t*(w.im-q.eval (M*w.re)),w.im-q.eval (M*w.re)))
    fun_prop

end OMA.Mo233454

open OMA.Mo233454 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_233454.main := by
  classical
  intro R G hd
  let S := R ∪ G
  obtain ⟨t,ht⟩ := generic S
  let M := 1 + ∑ z ∈ S, |coord t z|
  have hpos : 0 < M := by dsimp [M]; positivity
  have hval (z) (hz : z ∈ S) : |coord t z| < M := by
    have le := Finset.single_le_sum (f:=fun z => |coord t z|) (fun j _ => abs_nonneg _) hz
    dsimp [M]; linarith
  let d (z : ℂ) : ℝ := if z ∈ G then 0 else 2
  let q := Lagrange.interpolate S (coord t) (fun z => d z-z.im)
  have hq (z) (hz : z ∈ S) : q.eval (coord t z) = d z-z.im :=
    Lagrange.eval_interpolate_at_node _ ht hz
  let h := shear t M hpos.ne' q
  let U : MvPolynomial (Fin 2) ℝ := X 0 + C t * X 1
  let P := (C M⁻¹ * U)^2 + (X 1 + Polynomial.aeval U q)^2 - 1
  refine ⟨P,h,?_,?_,?_⟩
  · intro z
    let w : Fin 2 → ℝ := ![z.re,z.im]
    have hu : eval w U = coord t z := by simp [U,w,coord]
    have e : eval w (Polynomial.aeval U q) = q.eval (coord t z) := by
      have he := Polynomial.aeval_algHom_apply (aeval w : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ) U q
      change Polynomial.aeval (eval w U) q = eval w (Polynomial.aeval U q) at he
      simpa [hu] using he.symm
    have he : eval w P = ‖h z‖^2-1 := by
      simp only [P,map_sub,map_add,map_mul,map_pow,map_one,eval_C,eval_X,hu,e,Complex.sq_norm]
      change (M⁻¹ * coord t z)^2 + (z.im+q.eval (coord t z))^2 - 1 =
        coord t z/M*(coord t z/M)+(z.im+q.eval (coord t z))*(z.im+q.eval (coord t z))-1
      ring
    change eval w P = 0 ↔ ‖h z‖ = 1
    rw [he]
    constructor
    · intro hz; nlinarith [norm_nonneg (h z)]
    · intro hz; rw [hz]; norm_num
  · intro z hz
    have hs : z ∈ S := Finset.mem_union_right _ hz
    have y : (h z).im = 0 := by
      change z.im + q.eval (coord t z) = 0
      simp [hq z hs,d,hz]
    have hx : |(h z).re| ≤ 1 := by
      change |coord t z/M| ≤ 1
      rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
      exact (hval z hs).le
    have eq := (h z).sq_norm_sub_sq_re
    rw [y] at eq
    obtain ⟨lo,up⟩ := abs_le.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr up) (by linarith : 0 ≤ 1+(h z).re)]
  · intro z hz
    have hs : z ∈ S := Finset.mem_union_left _ hz
    have hn := Finset.disjoint_left.mp hd hz
    have y : (h z).im = 2 := by
      change z.im + q.eval (coord t z) = 2
      simp [hq z hs,d,hn]
    have le := Complex.im_le_norm (h z)
    linarith
