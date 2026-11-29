import OMAStatements.S_mo_422941

open OMA.S_mo_422941 Matrix

private def HasLift (w : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ g ∈ groupLift w, g.val = M

private lemma HasLift.prod {w : ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasLift w M) (j : HasLift w N) : HasLift w (M*N) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := j
  exact ⟨a*b, (groupLift w).mul_mem ha hb, rfl⟩

private lemma HasLift.inverse {w a b c d : ℂ} (h : HasLift w !![a,b;c,d]) :
    HasLift w !![d,-b;-c,a] := by
  obtain ⟨g,hg,hm⟩ := h
  refine ⟨g⁻¹,(groupLift w).inv_mem hg,?_⟩
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [hm] <;> rfl

private lemma pair_lifts (w : ℂ) (hw : w^2 = -w-1) :
    HasLift w !![-39 + (-4*w), 200 + (-80*w); -4 + (-2*w), 25 + (4*w)] ∧ HasLift w !![1 + (4*w), 4; w, 1] := by
  have A : HasLift w !![1,1;0,1] := by
    let g : SL2 := ⟨!![1,1;0,1], by norm_num [det_fin_two]⟩
    exact ⟨g,Subgroup.subset_closure (Or.inl rfl),rfl⟩
  have B : HasLift w !![1,0;-w,1] := by
    let g : SL2 := ⟨!![1,0;-w,1], by norm_num [det_fin_two]⟩
    exact ⟨g,Subgroup.subset_closure (Or.inr rfl),rfl⟩
  have Ai : HasLift w !![1, -1; 0, 1] := by simpa only [neg_neg, neg_zero, neg_add_rev, neg_mul, neg_one_mul] using A.inverse
  have Bi : HasLift w !![1, 0; w, 1] := by simpa only [neg_neg, neg_zero, neg_add_rev, neg_mul, neg_one_mul] using B.inverse
  have A2 : HasLift w !![1, 2; 0, 1] := by
    convert A.prod A using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have A4 : HasLift w !![1, 4; 0, 1] := by
    convert A2.prod A2 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have A6 : HasLift w !![1, 6; 0, 1] := by
    convert A4.prod A2 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have beta : HasLift w !![1 + (4*w), 4; w, 1] := by
    convert A4.prod Bi using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have beta2 : HasLift w !![-15 + (-4*w), 8 + (16*w); -4 + (-2*w), 1 + (4*w)] := by
    convert beta.prod beta using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have u1 : HasLift w !![1 + (w), -1; -w, 1] := by
    convert Ai.prod B using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have u2 : HasLift w !![1 + (w), w; -w, 1 + (-w)] := by
    convert u1.prod A using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have u3 : HasLift w !![0, w; 1 + (w), 1 + (-w)] := by
    convert u2.prod Bi using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have v1 : HasLift w !![1 + (w), 1; w, 1] := by
    convert A.prod Bi using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have v2 : HasLift w !![1 + (w), -w; w, 1 + (-w)] := by
    convert v1.prod Ai using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have v3 : HasLift w !![0, -w; -1 + (-w), 1 + (-w)] := by
    convert v2.prod B using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have vInv : HasLift w !![1 + (-w), w; 1 + (w), 0] := by
    convert v3.inverse using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have vInvU : HasLift w !![-1, 2 + (4*w); 0, -1] := by
    convert vInv.prod u3 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have trans : HasLift w !![-1, -4 + (4*w); 0, -1] := by
    convert A6.prod vInvU using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have transInv : HasLift w !![-1, 4 + (-4*w); 0, -1] := by
    convert trans.inverse using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have half : HasLift w !![39 + (4*w), -28 + (-44*w); 4 + (2*w), -1 + (-4*w)] := by
    convert trans.prod beta2 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  have alpha : HasLift w !![-39 + (-4*w), 200 + (-80*w); -4 + (-2*w), 25 + (4*w)] := by
    convert half.prod transInv using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [hw] <;> ring
  exact ⟨alpha,beta⟩

theorem OMA.solution : type_of% @OMA.S_mo_422941.main := by
  intro w hw hn
  have hfac : (w-1)*(w^2+w+1) = 0 := by linear_combination hw
  have hquad := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hn)
  have hw2 : w^2 = -w-1 := by linear_combination hquad
  obtain ⟨⟨a,ha,hA⟩, ⟨b,hb,hB⟩⟩ := pair_lifts w hw2
  refine ⟨a,ha,b,hb,?_,?_,?_⟩
  · refine ⟨196, by norm_num, ?_⟩
    rw [hA]; norm_num [Matrix.trace, Fin.sum_univ_two] <;> ring
  · rintro ⟨v,hv,he⟩
    have ht : Matrix.trace b.val ^ 2 = -12 := by
      rw [hB]; simp [Matrix.trace, Fin.sum_univ_two]
      linear_combination 16*hquad
    have H := congrArg Complex.re (ht.symm.trans he)
    norm_num at H
    linarith
  · let r : ℝ := 2 / Real.sqrt 3
    have hr : 0 < r := by dsimp [r]; positivity
    have hrr : r^2 = 4/3 := by norm_num [r, div_pow, Real.sq_sqrt]
    let circle (c : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ (q.1-(c+r))*(q.1-(c-r))+q.2^2=0}
    have fixA (t : ℝ) (ht : t^2=4/3) : fixesFinite a (2 + (↑(4+t) : ℂ)*(1-w)) := by
      have ht' : (t:ℂ)^2=4/3 := by
        rw [← Complex.ofReal_pow, ht, Complex.ofReal_div]
        norm_num
      unfold fixesFinite
      rw [hA]
      change (-39+(-4*w))*(2+(↑(4+t):ℂ)*(1-w))+(200+(-80*w)) =
        (2+(↑(4+t):ℂ)*(1-w))*((-4+(-2*w))*(2+(↑(4+t):ℂ)*(1-w))+(25+4*w))
      push_cast
      ring_nf
      simp only [hw2,hw,ht']
      ring
    have fixB (t : ℝ) (ht : t^2=4/3) : fixesFinite b (2 + (t:ℂ)*(1-w)) := by
      have ht' : (t:ℂ)^2=4/3 := by
        rw [← Complex.ofReal_pow, ht, Complex.ofReal_div]
        norm_num
      unfold fixesFinite
      rw [hB]
      change (1+4*w)*(2+(t:ℂ)*(1-w))+4 =
        (2+(t:ℂ)*(1-w))*(w*(2+(t:ℂ)*(1-w))+1)
      ring_nf
      simp only [hw2,hw,ht']
      ring
    have hneg : (-r)^2=4/3 := by simpa using hrr
    refine ⟨2,1-w,circle 4,circle 0,sub_ne_zero.mpr (Ne.symm hn),?_,?_,?_⟩
    · left
      refine ⟨4+r,4-r,by linarith,fixA r hrr,?_,rfl⟩
      simpa only [sub_eq_add_neg] using fixA (-r) hneg
    · left
      refine ⟨r,-r,by linarith,fixB r hrr,fixB (-r) hneg,?_⟩
      simp [circle]
    · apply Set.disjoint_left.mpr
      rintro ⟨x,y⟩ h1 h2
      change 0 < y ∧ (x - (4+r))*(x-(4-r))+y^2=0 at h1
      change 0 < y ∧ (x - (0+r))*(x-(0-r))+y^2=0 at h2
      have hx : x=2 := by nlinarith [h1.2,h2.2]
      nlinarith [h2.2,sq_nonneg y,hrr,congrArg (fun u : ℝ => u^2) hx]
