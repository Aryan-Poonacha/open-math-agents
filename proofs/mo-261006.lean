import OMAStatements.S_mo_261006

open OMA.S_mo_261006 Matrix

private noncomputable def scale {n : ℕ} (k : Fin n) : Fin n ⊕ Fin n → ℂ
  | .inl i => if i=k then 2 else 1
  | .inr i => if i=k then 1/2 else 1

private lemma scale_mem {n : ℕ} (k : Fin n) : diagonal (scale k) ∈ Sp n := by
  apply SymplecticGroup.mem_iff'.mpr
  ext i j
  rw [diagonal_transpose, mul_diagonal, diagonal_mul]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [Matrix.J]
    | inr j =>
      by_cases e : i=j
      · subst j; by_cases h : i=k <;> norm_num [scale, Matrix.J, h]
      · simp [Matrix.J, Matrix.one_apply, e]
  | inr i =>
    cases j with
    | inr j => simp [Matrix.J]
    | inl j =>
      by_cases e : i=j
      · subst j; by_cases h : i=k <;> norm_num [scale, Matrix.J, h]
      · simp [Matrix.J, Matrix.one_apply, e]

private lemma separates {n : ℕ} (i j : Fin n ⊕ Fin n) (h : i ≠ j) :
    ∃ k, scale k i ≠ scale k j := by
  rcases i with i|i <;> rcases j with j|j <;> refine ⟨i,?_⟩ <;>
    by_cases e : j=i <;> first | (subst j; norm_num [scale] at *) | norm_num [scale,e]

private lemma central_square {n : ℕ} (z : Sp n) (central : ∀ d : Sp n, d*z=z*d) : z*z=1 := by
  have off (i j : Fin n ⊕ Fin n) (h : i ≠ j) : z.val i j=0 := by
    obtain ⟨k,hk⟩ := separates i j h
    have eq := congrArg (fun a : Sp n => a.val i j) (central ⟨_,scale_mem k⟩)
    change (diagonal (scale k)*z.val) i j = (z.val*diagonal (scale k)) i j at eq
    rw [diagonal_mul,mul_diagonal] at eq
    apply (mul_eq_zero.mp (show (scale k i - scale k j)*z.val i j = 0 by linear_combination eq)).resolve_left
    exact sub_ne_zero.mpr hk
  have tr : z.val.transpose = z.val := by
    ext i j
    change z.val j i = z.val i j
    by_cases h : i=j
    · subst j; rfl
    · rw [off _ _ h, off _ _ (Ne.symm h)]
  let J := Matrix.J (Fin n) ℂ
  have comm : J*z.val = z.val*J :=
    congrArg Subtype.val (central (SymplecticGroup.symJ (Fin n) ℂ))
  have hz := SymplecticGroup.mem_iff'.mp z.property
  change z.val.transpose*J*z.val = J at hz
  have hh : -J*J = 1 := by simp [J,Matrix.J_squared]
  apply Subtype.ext
  change z.val*z.val=1
  calc
    _ = (-J*J)*(z.val*z.val) := by rw [hh,one_mul]
    _ = -J*(z.val.transpose*J*z.val) := by rw [tr,← comm]; simp only [mul_assoc]
    _ = 1 := by rw [hz,hh]

theorem OMA.solution : type_of% @OMA.S_mo_261006.main := by
  intro n
  constructor
  · rintro ⟨e⟩
    by_contra hn
    let J := Matrix.J (Fin n) ℂ
    let s : Herm n := ⟨Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ), by
      change (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)).conjTranspose * J * (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = J
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
      simp [Complex.star_def]⟩
    let z := e.symm s
    have central (d : Sp n) : d*z=z*d := by
      apply e.injective
      rw [map_mul,map_mul]
      change e d * e (e.symm s) = e (e.symm s) * e d
      simp only [e.apply_symm_apply]
      apply Subtype.ext
      change (e d).val*(Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))*(e d).val
      simp [mul_smul_comm, smul_mul_assoc]
    have eq := congrArg e (central_square z central)
    rw [map_mul,map_one] at eq
    change e (e.symm s)*e (e.symm s)=1 at eq
    rw [e.apply_symm_apply] at eq
    let i : Fin n ⊕ Fin n := Sum.inl ⟨0,Nat.pos_of_ne_zero hn⟩
    have H := congrArg (fun d : Herm n => d.val i i) eq
    change ((Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))*(Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))) i i = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) i i at H
    norm_num [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply, Matrix.neg_apply] at H
  · rintro rfl
    letI : Unique (Sp 0) := uniqueOfSubsingleton 1
    letI : Unique (Herm 0) := uniqueOfSubsingleton 1
    exact ⟨MulEquiv.ofUnique⟩
