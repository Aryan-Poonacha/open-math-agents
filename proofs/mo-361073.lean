import OMAStatements.S_mo_361073
open OMA.S_mo_361073 Matrix
open scoped Matrix.Norms.L2Operator BigOperators
namespace SpinExample
variable {n : ℕ}

noncomputable def alg (p : Bool) : Subalgebra ℂ (Op n) :=
  Algebra.adjoin ℂ (Set.range (obs p))

theorem norm_obs (p : Bool) (i : Fin n) : ‖obs p i‖ ≤ 1 := by
  rw [obs, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  simp only [signAt]
  split <;> simp

theorem mul_contract {A B : Op n} (h : ‖B‖ ≤ 1) : ‖A * B‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left h (norm_nonneg A))

theorem left_contract {A B : Op n} (h : ‖B‖ ≤ 1) : ‖B * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg A))

noncomputable def pinch (i : Fin n) (A : Op n) : Op n :=
  Matrix.of fun x y => if x i = y i then A x y else 0

theorem pinch_formula (p : Bool) (i : Fin n) (A : Op n) :
    pinch i A = (2:ℂ)⁻¹ • (A + obs p i * A * obs p i) := by
  ext x y
  simp only [pinch, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    obs, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, signAt]
  cases p <;> cases x i <;> cases y i <;> norm_num <;> ring

theorem pinch_contract (p : Bool) (i : Fin n) (A : Op n) : ‖pinch i A‖ ≤ ‖A‖ := by
  rw [pinch_formula p, norm_smul]
  norm_num
  linarith [norm_add_le A (obs p i * A * obs p i),
    mul_contract (A := obs p i * A) (norm_obs p i), left_contract (A := A) (norm_obs p i)]

theorem pinch_cost (p : Bool) (i : Fin n) (A : Op n)
    (h : ‖A * obs p i - obs p i * A‖ ≤ 1) : ‖A - pinch i A‖ ≤ 1/2 := by
  have he : A - pinch i A = (2:ℂ)⁻¹ • ((A * obs p i - obs p i * A) * obs p i) := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, pinch, Matrix.of_apply, obs,
      Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul, signAt, smul_eq_mul]
    cases p <;> cases x i <;> cases y i <;> norm_num <;> ring
  rw [he, norm_smul]
  norm_num
  linarith [mul_contract (A := A * obs p i - obs p i * A) (norm_obs p i)]

noncomputable def mask (s : Finset (Fin n)) (A : Op n) : Op n :=
  Matrix.of fun x y => if ∀ i ∈ s, x i = y i then A x y else 0

theorem mask_bound (p : Bool) (A : Op n) (h : ∀ i, ‖A * obs p i - obs p i * A‖ ≤ 1)
    (s : Finset (Fin n)) : ‖A - mask s A‖ ≤ s.card / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : mask ∅ A = A := by ext; simp [mask]
    simp [he]
  | @insert i s hi ih =>
    have he : pinch i A - mask (insert i s) A = pinch i (A - mask s A) := by
      ext x y
      by_cases hc : x i = y i <;> simp [pinch, mask, hc, Matrix.sub_apply]
    have hb := pinch_contract p i (A - mask s A)
    rw [← he] at hb
    have ht := norm_sub_le_norm_sub_add_norm_sub (A) (pinch i A) (mask (insert i s) A)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [pinch_cost p i A (h i)]

theorem filter_mem (p : Bool) (x : Bits n) (i : Fin n) :
    diagonal (fun y : Bits n => if y i = x i then (1:ℂ) else 0) ∈ alg p := by
  have he : diagonal (fun y : Bits n => if y i = x i then (1:ℂ) else 0) =
      (2:ℂ)⁻¹ • (1 + signAt p (x i) • obs p i) := by
    ext y z
    by_cases hy : y = z
    · subst z
      simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
        obs, smul_eq_mul, signAt]
      cases p <;> cases x i <;> cases y i <;> norm_num
    · simp [obs, hy]
  rw [he]
  exact (alg p).smul_mem ((alg p).add_mem (alg p).one_mem
    ((alg p).smul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) _)) _

theorem atom_mem (p : Bool) (x : Bits n) :
    diagonal (fun y => if y = x then (1:ℂ) else 0) ∈ alg p := by
  have h (s : Finset (Fin n)) :
      diagonal (fun y : Bits n => if ∀ i ∈ s, y i = x i then (1:ℂ) else 0) ∈ alg p := by
    induction s using Finset.induction_on with
    | empty => simp [Matrix.diagonal_one]
    | @insert i s hi ih =>
      have hm := (alg p).mul_mem (filter_mem p x i) ih
      rw [diagonal_mul_diagonal] at hm
      convert hm using 1
      congr 1
      funext y
      by_cases he : y i = x i <;> simp [he]
  simpa [← funext_iff] using h Finset.univ

theorem diag_mem (p : Bool) (f : Bits n → ℂ) : diagonal f ∈ alg p := by
  have he : diagonal f = ∑ x : Bits n, f x • diagonal (fun y => if y = x then (1:ℂ) else 0) := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.sum_apply, Matrix.smul_apply, hab]
  rw [he]
  exact (alg p).sum_mem fun x _ => (alg p).smul_mem (atom_mem p x) (f x)

theorem in_alg_diag (p : Bool) {D : Op n} (h : D ∈ alg p) :
    ∃ f : Bits n → ℂ, diagonal f = D := by
  have hsub : alg (n:=n) p ≤ (Matrix.diagonalAlgHom (n := Bits n) ℂ (α := ℂ)).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  exact hsub h

theorem upper (p : Bool) (A : Op n) (h : ∀ i, ‖A * obs p i - obs p i * A‖ ≤ 1) :
    Metric.infDist A (alg (n:=n) p : Set (Op n)) ≤ n/2 := by
  have he : mask Finset.univ A = diagonal (fun x => A x x) := by
    ext x y
    by_cases hxy : x = y
    · subst y; simp [mask]
    · simp [mask, ← funext_iff, hxy]
  have hb := mask_bound p A h Finset.univ
  rw [he] at hb
  exact (Metric.infDist_le_dist_of_mem (diag_mem p _)).trans (by simpa [dist_eq_norm] using hb)

def toggle (i : Fin n) (x : Bits n) : Bits n := Function.update x i (!(x i))

theorem toggle_twice (i : Fin n) (x : Bits n) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def flipPerm (i : Fin n) : Equiv.Perm (Bits n) where
  toFun := toggle i
  invFun := toggle i
  left_inv := toggle_twice i
  right_inv := toggle_twice i

noncomputable def flip (i : Fin n) : Op n := (flipPerm i).permMatrix ℂ

theorem flip_entry (i : Fin n) (x y : Bits n) :
    flip i x y = if toggle i x = y then 1 else 0 := by
  simp [flip, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, flipPerm, eq_comm]

theorem flip_adjoint (i : Fin n) : (flip i).conjTranspose = flip i := by
  rw [flip, Matrix.conjTranspose_permMatrix]
  rfl

noncomputable def witness (n : ℕ) : Op n := (2:ℂ)⁻¹ • ∑ i : Fin n, flip i

theorem witness_hermitian : (witness n).IsHermitian := by
  apply Matrix.IsHermitian.smul
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sum, flip_adjoint]
  · simp [IsSelfAdjoint]

theorem flip_relation (p : Bool) (j i : Fin n) :
    obs p i * flip j = if j = i then -(flip j * obs p i) else flip j * obs p i := by
  ext x y
  by_cases hji : j = i
  · subst j
    simp only [if_true, obs, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal, flip_entry]
    by_cases he : toggle i x = y
    · subst y
      simp only [if_true, mul_one, one_mul, toggle, Function.update_self, signAt]
      cases p <;> cases x i <;> norm_num
    · simp [he]
  · simp only [if_neg hji, obs, Matrix.diagonal_mul, Matrix.mul_diagonal, flip_entry]
    by_cases he : toggle j x = y
    · subst y
      simp [toggle, Function.update_of_ne (Ne.symm hji)]
    · simp [he]

theorem witness_admissible (p : Bool) (i : Fin n) :
    ‖witness n * obs p i - obs p i * witness n‖ ≤ 1 := by
  have he : witness n * obs p i - obs p i * witness n = flip i * obs p i := by
    rw [witness, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp_rw [flip_relation p _ i]
    have hs : (∑ j : Fin n, (flip j * obs p i -
        (if j = i then -(flip j * obs p i) else flip j * obs p i))) =
        flip i * obs p i + flip i * obs p i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · simp
    rw [hs, ← two_smul ℂ, smul_smul]
    norm_num
  rw [he]
  exact (mul_contract (norm_obs p i)).trans (Matrix.permMatrix_l2_opNorm_le (flipPerm i))

theorem witness_big : (n:ℝ) / 2 ≤ ‖witness n‖ := by
  let v : EuclideanSpace ℂ (Bits n) := WithLp.toLp 2 (fun _ => 1)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro hz
    have := congrArg (fun z : EuclideanSpace ℂ (Bits n) => z (fun _ => false)) hz
    simp [v] at this)
  have he : (EuclideanSpace.equiv (Bits n) ℂ).symm ((witness n) *ᵥ (v : Bits n → ℂ)) =
      ((n:ℂ)/2) • v := by
    ext x
    simp [witness, Matrix.smul_mulVec, Matrix.sum_mulVec, flip, Matrix.permMatrix_mulVec,
      v, div_eq_mul_inv, mul_comm]
  have hm := (witness n).l2_opNorm_mulVec v
  rw [he, norm_smul] at hm
  have hc : ‖(n:ℂ)/2‖ = (n:ℝ)/2 := by simp
  rw [hc] at hm
  exact (le_of_mul_le_mul_right hm hv)

def phase (x : Bits n) : ℂ := ∏ i, signAt true (x i)

theorem phase_sq (x : Bits n) : phase x * phase x = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  unfold signAt
  split <;> norm_num

theorem phase_flip (i : Fin n) (x : Bits n) : phase (toggle i x) = - phase x := by
  unfold phase
  rw [← Finset.mul_prod_erase Finset.univ (fun j => signAt true (toggle i x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => signAt true (x j)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, signAt true (toggle i x j)) =
      ∏ j ∈ Finset.univ.erase i, signAt true (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [toggle, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [toggle, Function.update_self]
  cases x i <;> simp [signAt]

noncomputable def parity (n : ℕ) : Op n := diagonal phase

theorem norm_parity : ‖parity n‖ ≤ 1 := by
  rw [parity, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  have hs := congrArg norm (phase_sq x)
  rw [norm_mul, norm_one] at hs
  nlinarith

theorem parity_flip (i : Fin n) : parity n * flip i * parity n = -flip i := by
  ext x y
  simp only [parity, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, flip_entry]
  by_cases h : toggle i x = y
  · subst y
    simp [phase_flip, phase_sq]
  · simp [h]

theorem parity_witness : parity n * witness n * parity n = -witness n := by
  rw [witness, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp_rw [parity_flip]
  simp

theorem parity_diagonal (f : Bits n → ℂ) :
    parity n * diagonal f * parity n = diagonal f := by
  ext x y
  simp only [parity, Matrix.mul_diagonal, Matrix.diagonal_apply]
  split
  · subst y
    rw [mul_right_comm, phase_sq, one_mul]
  · simp

theorem lower (p : Bool) : (n:ℝ)/2 ≤ Metric.infDist (witness n) (alg (n:=n) p : Set (Op n)) := by
  apply (Metric.le_infDist ⟨0, (alg p).zero_mem⟩).mpr
  intro D hD
  obtain ⟨f, rfl⟩ := in_alg_diag p hD
  rw [dist_eq_norm]
  have he : parity n * (witness n - diagonal f) * parity n = -witness n - diagonal f := by
    rw [mul_sub, sub_mul, parity_witness, parity_diagonal]
  have hn : ‖-witness n - diagonal f‖ ≤ ‖witness n - diagonal f‖ := by
    rw [← he]
    exact (mul_contract norm_parity).trans (left_contract norm_parity)
  have ht := norm_sub_le (witness n - diagonal f) (-witness n - diagonal f)
  have hd : (witness n - diagonal f) - (-witness n - diagonal f) = (2:ℂ) • witness n := by
    rw [two_smul]; abel
  rw [hd, norm_smul] at ht
  norm_num at ht
  linarith [witness_big (n:=n)]

end SpinExample

theorem OMA.solution : type_of% @OMA.S_mo_361073.main := by
  intro n _ p
  constructor
  · refine ⟨SpinExample.witness n, SpinExample.witness_hermitian, SpinExample.witness_admissible p, ?_⟩
    exact le_antisymm (SpinExample.lower p)
      (SpinExample.upper p _ (SpinExample.witness_admissible p))
  · rintro _ ⟨M, _, h, rfl⟩
    exact SpinExample.upper p M h
