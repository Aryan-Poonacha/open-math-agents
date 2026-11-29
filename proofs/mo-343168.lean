import OMAStatements.S_mo_343168

open OMA.S_mo_343168

private theorem cons2 {α : Type} {m : ℕ} (a : α) (v : Fin (m+2) → α) :
    Matrix.vecCons a v (2 : Fin (m+3)) = v 1 := rfl

private theorem cons3 {α : Type} {m : ℕ} (a : α) (v : Fin (m+3) → α) :
    Matrix.vecCons a v (3 : Fin (m+4)) = v 2 := rfl

private theorem cons4 {α : Type} {m : ℕ} (a : α) (v : Fin (m+4) → α) :
    Matrix.vecCons a v (4 : Fin (m+5)) = v 3 := rfl

private theorem cons5 {α : Type} {m : ℕ} (a : α) (v : Fin (m+5) → α) :
    Matrix.vecCons a v (5 : Fin (m+6)) = v 4 := rfl

private theorem mul_entry {R : Type} [Semiring R] (A B : M6 R) (i j : Fin 6) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j +
      A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

-- The three integral root matrices are square-zero.
private def root (k : Fin 3) : M6 ℤ := fun i j =>
  if (i,j) = (![3,1,2] k, ![1,0,1] k) then 1
  else if (i,j) = (![4,5,4] k, ![2,4,3] k) then -1 else 0

private theorem root_sq (k : Fin 3) : root k * root k = 0 := by
  fin_cases k <;> decide

private def gen (k : Fin 3) : integralGroup :=
  ⟨⟨1 + root k, 1 - root k, by
      simp [mul_sub, add_mul, root_sq], by simp [sub_mul, mul_add, root_sq]⟩, by
    change (1 + root k).transpose * J ℤ * (1 + root k) = J ℤ
    fin_cases k <;> decide⟩

private theorem root_pow (k : Fin 3) (n : ℕ) :
    ((gen k ^ n).val.val) = 1 + n • root k := by
  change (1 + root k) ^ n = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, succ_nsmul]
    simp [mul_add, add_mul, mul_assoc, root_sq, add_assoc]

-- Explicit upper triangular factors at a nonzero parameter t.
private noncomputable def P (t : ℂ) : M6 ℂ :=
  let a := t⁻¹
  !![a^2, -a^3, 0, 1, 0, 0;
     0, -a^2, a^3, t, 1, 0;
     0, 0, a^2, 0, t, 0;
     0, 0, 0, t^2, t, 1;
     0, 0, 0, 0, -t^2, -t;
     0, 0, 0, 0, 0, t^2]

private noncomputable def D (t : ℂ) : M6 ℂ :=
  let a := t⁻¹
  !![1,0,-a^2,0,a^3,0;
     0,1,a,0,0,-a^3;
     0,0,1,0,0,0;
     0,0,0,1,-a,a^2;
     0,0,0,0,1,0;
     0,0,0,0,0,1]

private theorem J_left (M : M6 ℂ) (i j : Fin 6) :
    (J ℂ * M) i j = M (Fin.rev i) j := by
  fin_cases i <;> norm_num [mul_entry, J, Fin.rev] <;> rfl

private theorem isoP (t : ℂ) (ht : t ≠ 0) :
    (P t).transpose * J ℂ * P t = J ℂ := by
  rw [mul_assoc]
  ext i j
  rw [mul_entry]
  simp only [J_left, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [P, J, Fin.rev, Matrix.of_apply,cons2,cons3,cons4,cons5,ht] <;>
    field_simp <;> ring

private theorem isoD (t : ℂ) :
    (D t).transpose * J ℂ * D t = J ℂ := by
  rw [mul_assoc]
  ext i j
  rw [mul_entry]
  simp only [J_left, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [D, J, Fin.rev, Matrix.of_apply,cons2,cons3,cons4,cons5]

private theorem J_sq : J ℂ * J ℂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J_left,J,Fin.rev,Matrix.one_apply]

private noncomputable def asUnit (A : M6 ℂ) (h : A.transpose * J ℂ * A = J ℂ) :
    (M6 ℂ)ˣ :=
  let inv := J ℂ * A.transpose * J ℂ
  have hi : inv * A = 1 := by
    change J ℂ * A.transpose * J ℂ * A = 1
    calc
      _ = J ℂ * (A.transpose * J ℂ * A) := by simp only [mul_assoc]
      _ = 1 := by rw [h,J_sq]
  ⟨A,inv,mul_eq_one_comm.mp hi,hi⟩

private theorem upperP (t : ℂ) (i j : Fin 6) (h : j < i) : P t i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private theorem upperD (t : ℂ) (i j : Fin 6) (h : j < i) : D t i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

-- The integral product at exponent n specializes to the following polynomial matrix.
private def productMatrix {R : Type} [Ring R] (t : R) : M6 R :=
  !![1,0,0,0,0,0;
     t,1,0,0,0,0;
     0,t,1,0,0,0;
     t^2,t,0,1,0,0;
     0,-t^2,-t,-t,1,0;
     0,0,0,t^2,-t,1]

set_option maxHeartbeats 3000000 in
private theorem gen_product (n : ℕ) :
    ((gen 0 ^ n * gen 1 ^ n * gen 2 ^ n).val.val) = productMatrix (n : ℤ) := by
  change ((gen 0 ^ n).val.val * (gen 1 ^ n).val.val * (gen 2 ^ n).val.val) = _
  simp only [root_pow]
  ext i j
  simp only [mul_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [root,productMatrix,Matrix.of_apply,nsmul_eq_mul,cons2,cons3,cons4,cons5,Fin.ext_iff,Prod.ext_iff] <;> ring

private theorem cell_right (M : M6 ℂ) (i j : Fin 6) :
    (M * cellRep) i j = M i ((![3,4,0,5,1,2] : Fin 6 → Fin 6) j) := by
  fin_cases j <;> norm_num [mul_entry,cellRep,cons2,cons3,cons4,cons5,Fin.ext_iff]

private theorem factor (t : ℂ) (ht : t ≠ 0) :
    productMatrix t = P t * cellRep * D t := by
  ext i j
  rw [mul_entry]
  simp only [cell_right]
  fin_cases i <;> fin_cases j <;>
    norm_num [productMatrix,P,D,Matrix.of_apply,cons2,cons3,cons4,cons5,ht] <;> field_simp <;> ring

private theorem product_cast (n : ℕ) :
    (productMatrix (n : ℤ)).map (fun z : ℤ => (z : ℂ)) = productMatrix (n : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply,productMatrix,Matrix.of_apply,cons2,cons3,cons4,cons5]

theorem OMA.solution : type_of% @OMA.S_mo_343168.main := by
  intro G _ _
  let n := G.index
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have ht : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  let g := gen 0 ^ n * gen 1 ^ n * gen 2 ^ n
  have hg : g ∈ G := G.mul_mem (G.mul_mem (G.pow_index_mem _) (G.pow_index_mem _)) (G.pow_index_mem _)
  refine ⟨⟨g,hg⟩,asUnit _ (isoP n ht),asUnit _ (isoD n),⟨isoP n ht,upperP n⟩,
    ⟨isoD n,upperD n⟩,?_⟩
  change (gen 0 ^ n * gen 1 ^ n * gen 2 ^ n).val.val.map _ = P _ * cellRep * D _
  rw [gen_product,product_cast,factor _ ht]
