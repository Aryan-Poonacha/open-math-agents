import OMAStatements.S_mo_375073

open OMA.S_mo_375073 Set Filter
open scoped Topology

private lemma interval_constant {a : ℝ} {f : ℝ → ℂ}
    (h : ∀ s ∈ Ioo (-a) a, HasDerivAt f 0 s) {x y : ℝ}
    (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h s hs).deriv) hx hy

private lemma reverse_deriv {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (h : HasDerivAt f v (-s)) :
    HasDerivAt (fun t => f (-t)) (-v) s := by
  simpa only [Function.comp_def,neg_one_smul] using h.scomp s (hasDerivAt_neg s)

theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α hreg hnorm heven
  let T := deriv α
  let S := Ioo (-a) a
  have hzero : 0 ∈ S := ⟨neg_neg_of_pos ha, ha⟩
  have hneg {s : ℝ} (hs : s ∈ S) : -s ∈ S := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have unitT (s : ℝ) (hs : s ∈ S) : star (T s) * T s = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      show ‖T s‖ = 1 from hnorm s hs]
    norm_num
  have frenet (s : ℝ) (hs : s ∈ S) :
      deriv T s = Complex.I * (signedCurvature α s : ℂ) * T s := by
    have dT : HasDerivAt T (deriv T s) s := (hreg s hs).2.hasDerivAt
    have eqloc : (fun t => star (T t) * T t) =ᶠ[𝓝 s] fun _ => (1:ℂ) :=
      by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using unitT t ht
    have dd := (dT.star.mul dT).deriv.symm.trans (eqloc.deriv_eq.trans (deriv_const s (1:ℂ)))
    have realpart := congrArg Complex.re dd
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.zero_re] at realpart
    have eq : star (T s) * deriv T s = Complex.I * (signedCurvature α s : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
        linarith
      · simp [signedCurvature,T,Complex.mul_im]
    calc
      deriv T s = (star (T s) * T s) * deriv T s := by rw [unitT s hs,one_mul]
      _ = (star (T s) * deriv T s) * T s := by ring
      _ = _ := by rw [eq]
  have product (s : ℝ) (hs : s ∈ S) : T s * T (-s) = T 0 ^ 2 := by
    have dh (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun v => T v * T (-v)) 0 t := by
      have d1 : HasDerivAt T (deriv T t) t := (hreg t ht).2.hasDerivAt
      have d2 : HasDerivAt T (deriv T (-t)) (-t) := (hreg (-t) (hneg ht)).2.hasDerivAt
      apply (d1.mul (reverse_deriv d2)).congr_deriv
      rw [frenet t ht,frenet (-t) (hneg ht),heven t ht]
      ring
    simpa only [neg_zero,pow_two] using interval_constant dh hs hzero
  have refl (s : ℝ) (hs : s ∈ S) : α (-s) = normalReflection α (α s) := by
    have dh (t : ℝ) (ht : t ∈ S) :
        HasDerivAt (fun v => α (-v) - normalReflection α (α v)) 0 t := by
      have d1 : HasDerivAt α (T t) t := (hreg t ht).1.hasDerivAt
      have d2 : HasDerivAt α (T (-t)) (-t) := (hreg (-t) (hneg ht)).1.hasDerivAt
      have dr := (hasDerivAt_const t (α 0)).sub (HasDerivAt.const_mul (T 0 ^ 2) (d1.sub_const (α 0)).star)
      apply ((reverse_deriv d2).sub dr).congr_deriv
      have tx := congrArg (fun z : ℂ => star (T t) * z) (product t ht)
      change star (T t) * (T t * T (-t)) = star (T t) * T 0 ^ 2 at tx
      rw [← mul_assoc, unitT t ht,one_mul] at tx
      rw [tx]
      ring
    have e := interval_constant dh hs hzero
    change α (-s) - normalReflection α (α s) = α (-0) - normalReflection α (α 0) at e
    simpa [normalReflection,sub_eq_zero] using e
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨-s,hneg hs,refl s hs⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨α (-s),⟨-s,hneg hs,rfl⟩,by simpa using (refl (-s) (hneg hs)).symm⟩
