import OMAStatements.S_mo_239192

open OMA.S_mo_239192 Matrix

private theorem dsq (a b : Plane) : dist a b^2 = (a 0 - b 0)^2 + (a 1-b 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

private theorem weights (a b c d : Plane) :
    ∃ i j k l : ℝ, 0 < i^2+j^2+k^2+l^2 ∧ i+j+k+l=0 ∧
      i*a 0+j*b 0+k*c 0+l*d 0=0 ∧ i*a 1+j*b 1+k*c 1+l*d 1=0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,1,1,1; a 0,b 0,c 0,d 0; a 1,b 1,c 1,d 1; 0,0,0,0]
  have hd : M.det = 0 := M.det_eq_zero_of_row_eq_zero 3 (by intro j; fin_cases j <;> rfl)
  obtain ⟨w,hw,h⟩ := M.exists_mulVec_eq_zero_iff.mpr hd
  have pos : 0 < w 0^2+w 1^2+w 2^2+w 3^2 := by
    by_contra! hn
    apply hw
    ext i
    have hz (x : ℝ) (hh : x^2 ≤ 0) : x = 0 := by
      exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (le_antisymm hh (sq_nonneg _))
    fin_cases i
    · change w 0 = 0
      apply hz
      linarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    · change w 1 = 0
      apply hz
      linarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    · change w 2 = 0
      apply hz
      linarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
    · change w 3 = 0
      apply hz
      linarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
  refine ⟨w 0,w 1,w 2,w 3,pos,?_,?_,?_⟩
  · simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val] using congrFun h 0
  · simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val,mul_comm] using congrFun h 1
  · simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val,mul_comm] using congrFun h 2

private theorem pair_le {i j k l : ℝ} (h : i+j+k+l=0) : 4*i*j ≤ i^2+j^2+k^2+l^2 := by
  have hs : (i+j)^2 = (k+l)^2 := by rw [show i+j = -(k+l) by linarith]; ring
  nlinarith [sq_nonneg (i-j),sq_nonneg (k-l)]

private theorem lowerSq (a b c d : Plane)
    (hab : 1 ≤ dist a b) (hac : 1 ≤ dist a c) (had : 1 ≤ dist a d)
    (hbc : 1 ≤ dist b c) (hbd : 1 ≤ dist b d) (hcd : 1 ≤ dist c d) :
    8 ≤ dist a b^2+dist a c^2+dist a d^2+dist b c^2+dist b d^2+dist c d^2 := by
  obtain ⟨i,j,k,l,hpos,h0,h1,h2⟩ := weights a b c d
  let Q := i^2+j^2+k^2+l^2
  have hs : i*j*dist a b^2+i*k*dist a c^2+i*l*dist a d^2+
      j*k*dist b c^2+j*l*dist b d^2+k*l*dist c d^2 = 0 := by
    simp only [dsq]
    linear_combination (i*(a 0^2+a 1^2)+j*(b 0^2+b 1^2)+k*(c 0^2+c 1^2)+l*(d 0^2+d 1^2))*h0 -
      (i*a 0+j*b 0+k*c 0+l*d 0)*h1 - (i*a 1+j*b 1+k*c 1+l*d 1)*h2
  have hw : 2*(i*j+i*k+i*l+j*k+j*l+k*l) = -Q := by
    dsimp [Q]; linear_combination (i+j+k+l)*h0
  have bound (x y z t D : ℝ) (hh : x+y+z+t=0) (hq : x^2+y^2+z^2+t^2=Q) (hd : 1 ≤ D) :
      4*x*y*(D^2-1) ≤ Q*(D^2-1) :=
    mul_le_mul_of_nonneg_right ((pair_le hh).trans_eq hq) (by nlinarith [sq_nonneg (D-1)])
  have finish : Q*(8-(dist a b^2+dist a c^2+dist a d^2+dist b c^2+dist b d^2+dist c d^2)) ≤ 0 := by
    nlinarith only [hs,hw,
      bound i j k l _ h0 rfl hab, bound i k j l _ (by linarith) (by dsimp [Q]; ring) hac,
      bound i l j k _ (by linarith) (by dsimp [Q]; ring) had, bound j k i l _ (by linarith) (by dsimp [Q]; ring) hbc,
      bound j l i k _ (by linarith) (by dsimp [Q]; ring) hbd, bound k l i j _ (by linarith) (by dsimp [Q]; ring) hcd]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right finish hpos)

private theorem lowerDist (a b c d e f : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hs : 8 ≤ a^2+b^2+c^2+d^2+e^2+f^2) : 5+Real.sqrt 3 ≤ a+b+c+d+e+f := by
  let t := a+b+c+d+e+f-6
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have H (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ (x-1)*(y-1) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hh : 3 ≤ (1+t)^2 := by
    dsimp [t]
    nlinarith only [hs,H a b ha hb,H a c ha hc,H a d ha hd,H a e ha he,H a f ha hf,
      H b c hb hc,H b d hb hd,H b e hb he,H b f hb hf,H c d hc hd,H c e hc he,H c f hc hf,
      H d e hd he,H d f hd hf,H e f he hf]
  have hroot := (Real.sqrt_le_iff).mpr ⟨by linarith,hh⟩
  dsimp [t] at hroot
  linarith

private def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem dist_xy (x y z w r : ℝ) (hr : 0 ≤ r) (h : (x-z)^2+(y-w)^2 = r^2) :
    dist (xy x y) (xy z w) = r := (sq_eq_sq₀ dist_nonneg hr).mp ((dsq _ _).trans h)

theorem OMA.solution : type_of% @OMA.S_mo_239192.main := by
  let r := Real.sqrt 3
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = 3 := Real.sq_sqrt (by norm_num)
  let a := xy (-1/2) 0
  let b := xy (1/2) 0
  let c := xy 0 (r/2)
  let d := xy 0 (-r/2)
  have ab : dist a b = 1 := dist_xy _ _ _ _ _ (by norm_num) (by norm_num)
  have ac : dist a c = 1 := dist_xy _ _ _ _ _ (by norm_num) (by nlinarith)
  have ad : dist a d = 1 := dist_xy _ _ _ _ _ (by norm_num) (by nlinarith)
  have bc : dist b c = 1 := dist_xy _ _ _ _ _ (by norm_num) (by nlinarith)
  have bd : dist b d = 1 := dist_xy _ _ _ _ _ (by norm_num) (by nlinarith)
  have cd : dist c d = r := dist_xy _ _ _ _ _ hr (by ring)
  have hr1 : 1 ≤ r := by nlinarith
  constructor
  · constructor
    · exact ⟨a,b,c,d,ab.ge,ac.ge,ad.ge,bc.ge,bd.ge,hr1.trans cd.ge,by norm_num [ab,ac,ad,bc,bd,cd,hs]⟩
    · rintro s ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,rfl⟩
      exact lowerSq a b c d h1 h2 h3 h4 h5 h6
  · constructor
    · exact ⟨a,b,c,d,ab.ge,ac.ge,ad.ge,bc.ge,bd.ge,hr1.trans cd.ge,by simp [ab,ac,ad,bc,bd,cd,r]; ring⟩
    · rintro s ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,rfl⟩
      simpa using lowerDist _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 (lowerSq _ _ _ _ h1 h2 h3 h4 h5 h6)
