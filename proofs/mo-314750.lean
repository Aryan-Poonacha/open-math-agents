import OMAStatements.S_mo_314750

open Matrix OMA.S_mo_314750
private abbrev Bits (n : ℕ) := Fin n → Fin 2
private abbrev Mat (n : Type*) := Matrix n n ℂ
private def joinB {n : ℕ} (i : Fin 2) (w : Bits n) : Bits (n+1) := Fin.cons i w
private def splitB (n : ℕ) : Bits (n+1) ≃ Fin 2 × Bits n where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv := by intro x; simp [Fin.tail_cons]

private noncomputable def blk (n : ℕ) (U : Mat (Fin 2)) : Mat (Bits (n+1)) :=
  (blockDiagonal fun w : Bits n => if w=0 then U else 1).submatrix (splitB n) (splitB n)

private theorem blkOne (n : ℕ) : blk n 1=1 := by
  dsimp [blk]
  simp only [ite_self]
  rw [show (fun _ : Bits n => (1:Mat (Fin 2)))=1 by rfl,blockDiagonal_one,submatrix_one_equiv]

private theorem blkMul (n : ℕ) (U V : Mat (Fin 2)) : blk n (U*V)=blk n U * blk n V := by
  unfold blk
  rw [submatrix_mul_equiv,← blockDiagonal_mul]
  apply congrArg (fun f : Bits n → Mat (Fin 2) => (blockDiagonal f).submatrix (splitB n) (splitB n))
  funext w
  by_cases h : w=0 <;> simp [h,Pi.mul_apply]

private theorem blkStar (n : ℕ) (U : Mat (Fin 2)) : blk n (star U)=star (blk n U) := by
  unfold blk
  rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_submatrix,blockDiagonal_conjTranspose]
  apply congrArg (fun f : Bits n → Mat (Fin 2) => (blockDiagonal f).submatrix (splitB n) (splitB n))
  funext w
  by_cases h : w=0 <;> simp [h]

private noncomputable def rho (n : ℕ) : SU (Fin 2) →* SU (Bits (n+1)) where
  toFun U := ⟨blk n U.1,by
    apply mem_specialUnitaryGroup_iff.mpr
    obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.2
    constructor
    · rw [mem_unitaryGroup_iff,← blkStar,← blkMul,mem_unitaryGroup_iff.mp hu,blkOne]
    · simp only [blk,det_submatrix_equiv_self,det_blockDiagonal]
      apply Finset.prod_eq_one
      intro w _; by_cases hw : w=0 <;> simp [hw,hd]⟩
  map_one' := Subtype.ext (blkOne n)
  map_mul' U V := Subtype.ext (blkMul n U.1 V.1)

private theorem rhoEntry {n : ℕ} (U : SU (Fin 2)) (i j : Fin 2) (w : Bits n) :
    (rho n U).1 (joinB i w) (joinB j w) = (if w=0 then U.1 else 1) i j := by
  change (blockDiagonal (fun w : Bits n => if w=0 then U.1 else 1)) ((splitB n) (joinB i w)) ((splitB n) (joinB j w)) = _
  simp [splitB,joinB,Fin.tail_cons,blockDiagonal_apply]

private theorem rhoEmbedding (n : ℕ) : Topology.IsEmbedding (rho n) := by
  let cut : SU (Bits (n+1)) → Mat (Fin 2) := fun M => M.1.submatrix (fun i => joinB i 0) (fun i => joinB i 0)
  have hc : Continuous cut := by dsimp [cut]; fun_prop
  have hr : Continuous (rho n) := by
    apply Continuous.subtype_mk
    change Continuous (fun U : SU (Fin 2) => (blockDiagonal fun w : Bits n =>
      if w=0 then U.1 else 1).submatrix (splitB n) (splitB n))
    apply Continuous.matrix_submatrix
    apply Continuous.matrix_blockDiagonal
    apply continuous_pi
    intro w; by_cases hw : w=0 <;> simp [hw,continuous_subtype_val,continuous_const]
  apply Topology.IsEmbedding.of_comp hr hc
  have he : cut ∘ (rho n) = Subtype.val := by
    funext U
    ext i j
    exact (rhoEntry U i j 0).trans (by simp)
  rw [he]; exact Topology.IsEmbedding.subtypeVal

private theorem mirror (U : SU (Fin 2)) : U.1 0 0=star (U.1 1 1) := by
  obtain ⟨hu,hd⟩ := mem_specialUnitaryGroup_iff.mp U.2
  have hs := mem_unitaryGroup_iff'.mp hu
  have ha := mul_adjugate U.1
  rw [hd,one_smul] at ha
  have he : adjugate U.1 = star U.1 := by
    calc
      _ = (star U.1*U.1)*adjugate U.1 := by rw [hs,one_mul]
      _ = _ := by rw [mul_assoc,ha,mul_one]
  have h := congrArg (fun A : Mat (Fin 2) => A 1 1) he
  simpa [adjugate_fin_two,star_eq_conjTranspose] using h
private theorem rhoTrivial (m : ℕ) (U : SU (Fin 2)) (A : Fin (m+2) → SU (Fin 2))
    (h : ∀ x y, (rho (m+1) U).1 x y = ∏ i, (A i).1 (x i) (y i)) : U = 1 := by
  let w : Bits (m+1) := fun _ => 1
  have hw : w ≠ 0 := fun he => by have z:=congrFun he 0; change (1:Fin 2)=0 at z; exact (by decide : (1:Fin 2)≠0) z
  let P : ℂ := ∏ j : Fin (m+1), (A j.succ).1 1 1
  let Q : ℂ := ∏ j : Fin (m+1), (A j.succ).1 0 0
  have out (i j : Fin 2) : (1 : Mat (Fin 2)) i j=(A 0).1 i j*P := by
    have z:=h (joinB i w) (joinB j w)
    rw [rhoEntry,if_neg hw,Fin.prod_univ_succ] at z
    simpa [joinB,w,P,Fin.cons_succ] using z
  have innerE (i j : Fin 2) : U.1 i j=(A 0).1 i j*Q := by
    have z:=h (joinB i (0 : Bits (m+1))) (joinB j 0)
    rw [rhoEntry,if_pos rfl,Fin.prod_univ_succ] at z
    simpa [joinB,Q,Fin.cons_succ] using z
  have hP : P≠0 := fun hz => by have z:=out 0 0; simp [hz] at z
  have hQ : Q=star P := by
    unfold Q P; rw [show star (∏ j : Fin (m+1), (A j.succ).1 1 1) = ∏ j : Fin (m+1), star ((A j.succ).1 1 1) from map_prod (starRingEnd ℂ) _ _]; exact Finset.prod_congr rfl (fun i _ => mirror (A i.succ))
  have off (i j : Fin 2) (hn : i ≠ j) : U.1 i j=0 := by
    have z:=out i j
    rw [Matrix.one_apply_ne hn] at z
    rw [innerE, (mul_eq_zero.mp z.symm).resolve_right hP,zero_mul]
  have uu : U.1 0 0=1 := by
    rw [innerE,mirror (A 0),hQ,← star_mul',← out 1 1]; simp
  have ud := (mem_specialUnitaryGroup_iff.mp U.2).2
  rw [det_fin_two,uu,off 0 1 (by decide)] at ud
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using uu
  · simpa using off 0 1 (by decide)
  · simpa using off 1 0 (by decide)
  · simpa using ud

private theorem yesSU (m : ℕ) : admits (m+2) := by
  refine ⟨2,by decide,rho (m+1),rhoEmbedding _,?_⟩
  intro U ⟨A,hA⟩
  rw [rhoTrivial m U A hA,map_one]
  exact ⟨1,by simp⟩
private def phase (m : ℕ) : Fin (m+2) → ℂ := Fin.cons Complex.I (Fin.cons (-Complex.I) (fun _ => 1))

private noncomputable def pickSU (m : ℕ) : SU (Fin (m+2)) :=
  ⟨diagonal (phase m),by
    apply mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
      rw [← diagonal_one]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
        simp [phase,Complex.star_def,Complex.I_mul_I]
    · rw [det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ]
      simp [phase,Complex.I_mul_I]⟩

private theorem pickSq (m : ℕ) : (pickSU m)^2 ≠ 1 := by
  intro h
  rw [pow_two] at h
  have z := congrArg (fun U : SU (Fin (m+2)) => U.1 0 0) h
  change (diagonal (phase m)*diagonal (phase m)) 0 0=(1 : Mat (Fin (m+2))) 0 0 at z
  norm_num [diagonal_mul_diagonal,phase,Complex.I_mul_I] at z

private theorem allOneTensor (U : SU (Bits 1)) :
    ∃ A : Fin 1 → SU (Fin 2), ∀ x y, U.1 x y=∏ i, (A i).1 (x i) (y i) := by
  let e : Bits 1 ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  let V := U.1.submatrix e.symm e.symm
  have hu := mem_specialUnitaryGroup_iff.mp U.2
  have hv : V ∈ SU (Fin 2) := by
    apply mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [mem_unitaryGroup_iff]
      change U.1.submatrix e.symm e.symm * (U.1.submatrix e.symm e.symm)ᴴ=1
      rw [conjTranspose_submatrix,submatrix_mul_equiv]
      have hd := mem_unitaryGroup_iff.mp hu.1
      change U.1*U.1ᴴ=1 at hd
      rw [hd,submatrix_one_equiv]
    · exact (det_submatrix_equiv_self e.symm U.1).trans hu.2
  refine ⟨fun _ => ⟨V,hv⟩,?_⟩
  intro x y
  rw [Fin.prod_univ_one]
  change U.1 x y=U.1 (e.symm (e x)) (e.symm (e y))
  simp

private theorem noOne : ¬ admits 1 := by
  rintro ⟨k,hk,ρ,emb,hρ⟩
  obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2,by omega⟩
  let u := pickSU m
  obtain ⟨z,hz⟩ := hρ u (allOneTensor (ρ u))
  have hd := (mem_specialUnitaryGroup_iff.mp (ρ u).2).2
  rw [hz,det_smul,det_one,mul_one] at hd
  have hz2 : z^2=1 := by simpa [Bits,Fintype.card_fun] using hd
  apply pickSq m
  apply emb.injective
  rw [map_pow,pow_two,map_one]
  apply Subtype.ext
  change (ρ u).1*(ρ u).1=1
  rw [hz,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,← sq,hz2,one_smul]

private theorem noZero : ¬ admits 0 := by
  rintro ⟨k,hk,ρ,emb,_⟩
  obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2,by omega⟩
  apply pickSq m
  apply emb.injective
  apply Subtype.ext
  ext i j
  have hd := (mem_specialUnitaryGroup_iff.mp (ρ ((pickSU m)^2)).2).2
  rw [det_unique] at hd
  rw [map_one]
  have all (x y : Bits 0) : (ρ ((pickSU m)^2)).1 x y = 1 :=
    (congrArg₂ (ρ ((pickSU m)^2)).1 (Subsingleton.elim x _) (Subsingleton.elim y _)).trans hd
  have hij : i=j := Subsingleton.elim _ _
  subst j
  exact (all i i).trans (Matrix.one_apply_eq i).symm

theorem OMA.solution : type_of% @OMA.S_mo_314750.main := by
  intro n
  cases n with
  | zero => simp [noZero]
  | succ n =>
    cases n with
    | zero => simp [noOne]
    | succ m => exact ⟨fun _ => by omega, fun _ => yesSU m⟩
