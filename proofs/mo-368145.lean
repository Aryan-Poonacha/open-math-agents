import OMAStatements.S_mo_368145
/- Asaf Shachar (2020-08-02) anticipated a negative answer. The triangle construction and
its rigidity argument below are this submission's own. -/

open Set Filter Topology
open scoped ContDiff

namespace TriangleCycle

abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable def pt (a b : ℝ) : E := !₂[a,b]
def U : Set E := {x | 0 < x 0 ∧ 0 < x 1 ∧ 2*x 0 + x 1 < 2}
def T : Set E := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2*x 0 + x 1 ≤ 2}

theorem same {x y : E} (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

theorem coords (a b : ℝ) : pt a b 0 = a ∧ pt a b 1 = b := ⟨rfl,rfl⟩

theorem openU : IsOpen U := (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
  ((isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isOpen_lt ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (EuclideanSpace.proj 1).continuous) continuous_const))

theorem closedT : IsClosed T := (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
  ((isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).inter
    (isClosed_le ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (EuclideanSpace.proj 1).continuous) continuous_const))

theorem mid_mem : pt (1/4) (1/2) ∈ U := by
  change 0 < (1/4 : ℝ) ∧ 0 < (1/2 : ℝ) ∧ 2*(1/4 : ℝ) + 1/2 < 2
  norm_num

theorem connectedU : IsConnected U := by
  refine ⟨⟨_,mid_mem⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀,hx₁,hxs⟩ := hx
  obtain ⟨hy₀,hy₁,hys⟩ := hy
  change 0 < a*x 0+b*y 0 ∧ 0 < a*x 1+b*y 1 ∧
    2*(a*x 0+b*y 0)+(a*x 1+b*y 1)<2
  have pos (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h|h
    · subst a; simp_all
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  refine ⟨pos _ _ hx₀ hy₀, pos _ _ hx₁ hy₁, ?_⟩
  nlinarith [pos _ _ (sub_pos.mpr hxs) (sub_pos.mpr hys)]

theorem boundedU : Bornology.IsBounded U := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨3,fun x ⟨h₀,h₁,hs⟩ => ?_⟩
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  nlinarith [mul_nonneg h₀.le (show 0 ≤ 1-x 0 by linarith),
    mul_nonneg h₁.le (show 0 ≤ 2-x 1 by linarith),norm_nonneg x]

theorem closureU : closure U = T := by
  have hUT : U ⊆ T := fun _ ⟨h,k,l⟩ => ⟨h.le,k.le,l.le⟩
  apply subset_antisymm (closure_minimal hUT closedT)
  intro x hx
  obtain ⟨h₀,h₁,hs⟩ := hx
  let f (t : ℝ) := (1-t) • x + t • pt (1/4) (1/2)
  have hm : MapsTo f (Ioo 0 1) U := by
    intro t ht
    obtain ⟨ht,h1t⟩ := ht
    change 0 < (1-t)*x 0+t*(1/4) ∧ 0 < (1-t)*x 1+t*(1/2) ∧
      2*((1-t)*x 0+t*(1/4))+((1-t)*x 1+t*(1/2)) < 2
    refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h1t.le) h₀],
      by nlinarith [mul_nonneg (sub_nonneg.mpr h1t.le) h₁], ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h1t.le) (sub_nonneg.mpr hs)]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hm0 := hm.closure hf (x := (0 : ℝ)) (by simp [closure_Ioo zero_ne_one])
  simpa [f] using hm0

theorem dsq (x y : E) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq]

theorem endpoints {x y : E} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y ^ 2 = 5) :
    (x = pt 1 0 ∧ y = pt 0 2) ∨ (x = pt 0 2 ∧ y = pt 1 0) := by
  obtain ⟨hx₀,hx₁,hxs⟩ := hx
  obtain ⟨hy₀,hy₁,hys⟩ := hy
  rw [dsq] at hd
  have h (a b : ℝ) {K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ K) (hb' : b ≤ K) :
      (a-b)^2 ≤ K^2 := by
    have hp : 0 ≤ K-(a-b) := by linarith
    have hm : 0 ≤ K+(a-b) := by linarith
    nlinarith [mul_nonneg hp hm]
  have h₀ := h _ _ (K := 1) hx₀ hy₀ (by linarith) (by linarith)
  have h₁ := h _ _ (K := 2) hx₁ hy₁ (by linarith) (by linarith)
  have hz : (x 1-y 1-2)*(x 1-y 1+2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with H|H
  · have hxy : x 1 = 2 := by linarith
    have hyz : y 1 = 0 := by linarith
    have hxz : x 0 = 0 := by linarith
    have hyy : y 0 = 1 := by
      rw [hxy,hyz,hxz] at hd
      have hp : (y 0-1)*(y 0+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hp with h|h <;> linarith
    exact Or.inr ⟨same hxz hxy,same hyy hyz⟩
  · have hxy : y 1 = 2 := by linarith
    have hxz : x 1 = 0 := by linarith
    have hyz : y 0 = 0 := by linarith
    have hxx : x 0 = 1 := by
      rw [hxy,hyz,hxz] at hd
      have hp : (x 0-1)*(x 0+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hp with h|h <;> linarith
    exact Or.inl ⟨same hxx hxz,same hyz hxy⟩

theorem rigid (φ : E →ᵃⁱ[ℝ] E) (hu : MapsTo φ U U) (x : E) : φ x = x := by
  have hT : MapsTo φ T T := by simpa only [closureU] using hu.closure φ.continuous
  let P := pt 0 0
  let Q := pt 1 0
  let R := pt 0 2
  have hp : P ∈ T := by change (0:ℝ) ≤ 0 ∧ 0 ≤ (0:ℝ) ∧ 2*0+0 ≤ (2:ℝ); norm_num
  have hq : Q ∈ T := by change (0:ℝ) ≤ 1 ∧ 0 ≤ (0:ℝ) ∧ 2*1+0 ≤ (2:ℝ); norm_num
  have hr : R ∈ T := by change (0:ℝ) ≤ 0 ∧ 0 ≤ (2:ℝ) ∧ 2*0+2 ≤ (2:ℝ); norm_num
  have hdist (v w : E) : dist (φ v) (φ w)^2 = dist v w ^ 2 := by rw [φ.dist_map]
  have hQR := hdist Q R
  have hdq : dist Q R ^ 2 = 5 := by rw [dsq]; change ((1:ℝ)-0)^2+(0-2)^2=5; norm_num
  have hPQ := hdist P Q
  have hPR := hdist P R
  obtain ⟨h₀,h₁,hs⟩ := hT hp
  have hz : φ P = P ∧ φ Q = Q ∧ φ R = R := by
    rcases endpoints (hT hq) (hT hr) (hQR.trans hdq) with ⟨hq',hr'⟩|⟨hq',hr'⟩
    · rw [hq',dsq,dsq] at hPQ
      rw [hr',dsq,dsq] at hPR
      change (φ P 0 - 1)^2 + (φ P 1 - 0)^2 = (0-1)^2+(0-0)^2 at hPQ
      change (φ P 0 - 0)^2 + (φ P 1 - 2)^2 = (0-0)^2+(0-2)^2 at hPR
      have hv : φ P 1 = φ P 0/2 := by nlinarith
      rw [hv] at hPQ
      have hroot : φ P 0 * (5*φ P 0-8) = 0 := by nlinarith
      rcases mul_eq_zero.mp hroot with h|h
      · exact ⟨same h (by change φ P 1 = 0; linarith),hq',hr'⟩
      · linarith
    · rw [hq',dsq,dsq] at hPQ
      rw [hr',dsq,dsq] at hPR
      change (φ P 0 - 0)^2 + (φ P 1 - 2)^2 = (0-1)^2+(0-0)^2 at hPQ
      change (φ P 0 - 1)^2 + (φ P 1 - 0)^2 = (0-0)^2+(0-2)^2 at hPR
      have hv : φ P 1 = (φ P 0+3)/2 := by nlinarith
      rw [hv] at hPQ
      have hroot : (φ P 0 - 1)*(5*φ P 0+3) = 0 := by nlinarith
      rcases mul_eq_zero.mp hroot with h|h <;> linarith
  obtain ⟨hP,hQ,hR⟩ := hz
  have p := hdist x P
  have q := hdist x Q
  have r := hdist x R
  rw [hP,dsq,dsq] at p
  rw [hQ,dsq,dsq] at q
  rw [hR,dsq,dsq] at r
  change (φ x 0-0)^2+(φ x 1-0)^2=(x 0-0)^2+(x 1-0)^2 at p
  change (φ x 0-1)^2+(φ x 1-0)^2=(x 0-1)^2+(x 1-0)^2 at q
  change (φ x 0-0)^2+(φ x 1-2)^2=(x 0-0)^2+(x 1-2)^2 at r
  apply same <;> nlinarith

noncomputable def A : E →L[ℝ] E :=
  (EuclideanSpace.proj 0).smulRight (pt (-1) 2) + (EuclideanSpace.proj 1).smulRight (pt (-1/2) 0)
noncomputable def B : E →L[ℝ] E :=
  (EuclideanSpace.proj 0).smulRight (pt 0 (-2)) + (EuclideanSpace.proj 1).smulRight (pt (1/2) (-1))
noncomputable def F (x : E) := pt 1 0 + A x
noncomputable def G (x : E) := pt 0 2 + B x

theorem f0 (x) : F x 0 = 1-x 0-x 1/2 := by
  change 1+(x 0*(-1)+x 1*(-1/2)) = _
  ring
theorem f1 (x) : F x 1 = 2*x 0 := by
  change 0+(x 0*2+x 1*0) = _
  ring
theorem g0 (x) : G x 0 = x 1/2 := by
  change 0+(x 0*0+x 1*(1/2)) = _
  ring
theorem g1 (x) : G x 1 = 2-2*x 0-x 1 := by
  change 2+(x 0*(-2)+x 1*(-1)) = _
  ring

theorem gram (x : E) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => fderiv ℝ F x (EuclideanSpace.single j 1) i
    (M.transpose * M).charpoly = Polynomial.X ^ 2 - Polynomial.C (21/4:ℝ) * Polynomial.X + 1 := by
  have hd : fderiv ℝ F x = A := (A.hasFDerivAt.const_add (pt 1 0)).fderiv
  dsimp only
  rw [hd]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1,-1/2;2,0]
  have hM : (fun i j => A (EuclideanSpace.single j 1) i) = M := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,pt,M,PiLp.single_apply,ContinuousLinearMap.smulRight_apply]
  rw [hM,Matrix.charpoly_fin_two]
  have htr : (M.transpose*M).trace = 21/4 := by
    norm_num [M,Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply]
  have hdet : (M.transpose*M).det = 1 := by
    norm_num [M,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  rw [htr,hdet,Polynomial.C_1]

end TriangleCycle

open TriangleCycle

theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro H
  let a := (Real.sqrt 29 - Real.sqrt 13) / 4
  let b := (Real.sqrt 29 + Real.sqrt 13) / 4
  have h29 := Real.sq_sqrt (show (0:ℝ)≤29 by norm_num)
  have h13 := Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
  have ha : 0 < a := by dsimp [a]; have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 29); linarith
  have hab : a < b := by dsimp [a,b]; have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<13); linarith
  have hone : a*b = 1 := by dsimp [a,b]; nlinarith
  have hsum : a^2+b^2=21/4 := by dsimp [a,b]; nlinarith
  obtain ⟨φ,ψ,hφ,hψ,he⟩ := H U a b F G openU connectedU boundedU ha hab hone
    (by rintro x ⟨h,k,l⟩; change 0<F x 0 ∧ 0<F x 1 ∧ 2*F x 0+F x 1<2; rw [f0,f1]; exact ⟨by linarith,by linarith,by linarith⟩)
    (by rintro x ⟨h,k,l⟩; change 0<G x 0 ∧ 0<G x 1 ∧ 2*G x 0+G x 1<2; rw [g0,g1]; exact ⟨by linarith,by linarith,by linarith⟩)
    (by intro x _; apply same <;> simp only [g0,g1,f0,f1] <;> ring)
    (by intro x _; apply same <;> simp only [g0,g1,f0,f1] <;> ring)
    ((contDiff_const.add A.contDiff).contDiffOn)
    ((contDiff_const.add B.contDiff).contDiffOn)
    (by
      intro x _
      refine (gram x).trans ?_
      have hp : a^2*b^2=1 := by rw [← mul_pow,hone,one_pow]
      rw [← hsum, Polynomial.C_add]
      calc
        _ = Polynomial.X^2 - (Polynomial.C (a^2)+Polynomial.C (b^2))*Polynomial.X +
            Polynomial.C (a^2)*Polynomial.C (b^2) := by rw [← Polynomial.C_mul,hp,Polynomial.C_1]
        _ = _ := by ring)
  have hh := he _ mid_mem
  rw [rigid φ hφ,rigid ψ hψ] at hh
  have hv := congrArg (fun p : E => p 0) hh
  change F _ 0 = G _ 0 at hv
  rw [f0,g0] at hv
  norm_num [pt] at hv
