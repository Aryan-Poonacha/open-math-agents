import OMAStatements.S_mo_410198

open Set Metric

private def f (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 + x 1 * x 2, x 0 * x 1]

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2,3,by decide,f,?_,?_⟩
  · intro j u v h t
    fin_cases j
    · have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      ext k
      fin_cases k <;> simp [f,PiLp.add_apply,PiLp.smul_apply,h1,h2] <;> ring
    · have h0 := h 0 (by decide)
      have h2 := h 2 (by decide)
      ext k
      fin_cases k <;> simp [f,PiLp.add_apply,PiLp.smul_apply,h0,h2] <;> ring
    · have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      ext k
      fin_cases k <;> simp [f,PiLp.add_apply,PiLp.smul_apply,h0,h1] <;> ring
  · let p : EuclideanSpace ℝ (Fin 3) := !₂[0,0,1]
    have surj : Function.Surjective f := by
      intro y
      refine ⟨!₂[y 1,1,y 0-y 1], ?_⟩
      ext k
      fin_cases k <;> simp [f]
    have hp : f p = 0 := by ext k; fin_cases k <;> norm_num [f,p]
    refine ⟨p,by simp [surj.range_eq],1/2,by norm_num,?_⟩
    rintro ⟨ε,hε,h⟩
    let y : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1:Fin 2) (ε/2)
    have hy : y ∈ ball (f p) ε := by
      rw [hp,mem_ball,dist_zero_right,PiLp.norm_single]
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    obtain ⟨x,hx,he⟩ := h hy
    have hd := (PiLp.dist_apply_le x p (2 : Fin 3)).trans_lt (mem_ball.mp hx)
    change dist (x 2) (1:ℝ) < 1/2 at hd
    rw [Real.dist_eq, abs_lt] at hd
    have z0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) he
    have z1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) he
    simp [f,y,PiLp.single_apply] at z0 z1
    have xx : x 0 = -(x 1 * x 2) := by linarith
    rw [xx] at z1
    nlinarith [mul_nonneg (sq_nonneg (x 1)) (show 0 ≤ x 2 by linarith [hd.1])]
