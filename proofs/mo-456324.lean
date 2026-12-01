import OMAStatements.S_mo_456324
/- The counterexample and proof are our own. -/

open OMA.S_mo_456324

private noncomputable def a : ℝ := Real.sqrt 3
private theorem asq : a^2 = 3 := Real.sq_sqrt (by norm_num)
private noncomputable def verts : Fin 3 → P := ![(0,2),(-a,-1),(a,-1)]
private noncomputable def normals : Fin 3 → P := ![(0,1),(-a/2,-1/2),(a/2,-1/2)]
private noncomputable def gp : Fin 3 → P := ![(0,0),(-2*a/3,-2/3),(2*a/3,-2/3)]
private noncomputable def gr : Fin 3 → ℝ := ![1,1/3,1/3]
private noncomputable def qp : Fin 3 → P := ![(-2*a/5,-2/5),(2*a/5,-2/5),(0,4/5)]

private theorem tri : triangle verts normals (fun _ ↦ 1) := by
  intro i
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [dot,normals] <;> nlinarith [asq]
  · fin_cases i <;> norm_num [dot,normals,verts] <;> nlinarith [asq]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num [dot,normals,verts] at * <;> nlinarith [asq]

private theorem gPack : packing normals (fun _ ↦ 1) gp gr := by
  intro i
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [gr]
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [dot,normals,gp,gr] <;> nlinarith [asq]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num [dsq,gp,gr] at * <;> nlinarith [asq]

private theorem qPack : packing normals (fun _ ↦ 1) qp (fun _ : Fin 3 ↦ (3/5:ℝ)) := by
  intro i
  refine ⟨by norm_num,?_,?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [dot,normals,qp] <;> nlinarith [asq]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num [dsq,qp] at * <;> nlinarith [asq]

private theorem centerBound {z : P} {s : ℝ} (hs : ∀ j, s ≤ dot (normals j) z + 1) :
    s ≤ 1 ∧ dsq (0,0) z ≤ 4*(1-s)^2 := by
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  change s ≤ (a/2)*z.1 + (-1/2)*z.2 + 1 at h₂
  norm_num [dot,normals] at h₀ h₁
  have ht : z.2 ≤ 2*(1-s) := by linarith
  have hb : 0 ≤ z.2+(1-s) := by linarith
  have hl : 0 ≤ 2*(1-s)-z.2-a*z.1 := by linarith
  have hr : 0 ≤ 2*(1-s)-z.2+a*z.1 := by linarith
  have hxx := mul_nonneg hl hr
  have hadd := mul_nonneg hb (sub_nonneg.mpr ht)
  have hsq := congrArg (fun t : ℝ ↦ t*z.1^2) asq
  constructor
  · linarith
  · simp only [dsq,zero_sub,neg_sq]
    nlinarith only [hxx,hadd,hsq]

private theorem greedy (i : Fin 3) (z : P) (s : ℝ) (hf : fits normals (fun _ ↦ 1) gp gr i z s) :
    s ≤ gr i := by
  obtain ⟨hs,hb,hsep⟩ := hf
  obtain ⟨hu,hc⟩ := centerBound hb
  have hsmall (hi : 0 < i) : s ≤ 1/3 := by
    have hh := hsep 0 hi
    norm_num [gp,gr] at hh
    by_contra! h
    nlinarith only [hc,hh,mul_pos (sub_pos.mpr h) (show 0 < 3-s by linarith)]
  fin_cases i
  · exact hu
  · exact hsmall (by decide)
  · exact hsmall (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := by
  intro H
  have h := H verts normals _ tri 3 gp gr gPack greedy qp _ qPack
  simp [Fin.sum_univ_succ,gr] at h
  linarith [Real.pi_pos]
