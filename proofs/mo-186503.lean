import OMAStatements.S_mo_186503

namespace Tensor186503
open Finset
def B {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x y : I → ℝ) :=
  ∑ i, ∑ j, x i * A i j * y j

private theorem plus {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x y : I → ℝ) :
    B A (x+y) (x+y) = B A x x + B A x y + B A y x + B A y y := by
  simp only [B,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

private theorem minus {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x y : I → ℝ) :
    B A (x-y) (x-y) = B A x x - B A x y - B A y x + B A y y := by
  simp only [B,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

private theorem symm {I : Type*} [Fintype I] {A : Matrix I I ℝ} (hs : A.IsSymm) (x y : I → ℝ) :
    B A y x = B A x y := by
  unfold B
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [hs.apply i j]; ring

def tensor {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℝ := fun x y => ∏ k, A (x k) (y k)
def pureV {d n : ℕ} (x : Fin n → Fin d → ℝ) (s : Fin n → Fin d) := ∏ k, x k (s k)

private theorem pureB {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin n → Fin d → ℝ) :
    B (tensor A n) (pureV x) (pureV y) = ∏ k, B A (x k) (y k) := by
  unfold B pureV tensor
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  simp only [prod_mul_distrib]

def blocks {d : ℕ} (m : ℕ) (h x y : Fin d → ℝ) : Fin (m+m+1) → Fin d → ℝ :=
  Fin.cons h (Fin.append (fun _ : Fin m => x) (fun _ : Fin m => y))

private theorem blockB {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (h x y g u v : Fin d → ℝ) :
    B (tensor A _) (pureV (blocks m h x y)) (pureV (blocks m g u v)) =
      B A h g * (B A x u * B A y v)^m := by
  rw [pureB,Fin.prod_univ_succ]
  simp only [blocks,Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_add,Fin.append_left,Fin.append_right,prod_const,card_univ,Fintype.card_fin,mul_pow]

private theorem positive {d : ℕ} (m : ℕ) {h x y : Fin d → ℝ}
    (hh : ∀ i, 0 ≤ h i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (s : Fin (m+m+1) → Fin d) :
    0 ≤ pureV (blocks m h x y) s := by
  apply prod_nonneg
  intro k _
  refine Fin.cases (hh _) (fun j => ?_) k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [blocks,Fin.cons_succ,Fin.append_left,Fin.append_right] using hx (s ((Fin.castAdd m _).succ))
  · simpa only [blocks,Fin.cons_succ,Fin.append_left,Fin.append_right] using hy (s ((Fin.natAdd m _).succ))

def unitV {d : ℕ} (i j : Fin d) : ℝ := if j=i then 1 else 0
private theorem unitsB {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    B A (unitV i) (unitV j) = A i j := by
  simp [B,unitV,ite_mul,mul_ite]

end Tensor186503

open Tensor186503 Finset Filter in
theorem OMA.solution : type_of% @OMA.S_mo_186503.main := by
  classical
  rintro ⟨d,A,hs,H,hps,hentry⟩
  have co (n : ℕ) (hn : 0<n) (x : (Fin n → Fin d) → ℝ) (hx : ∀ i,0≤x i) :
      0≤B (tensor A n) x x := H n hn x hx
  have base (x : Fin d → ℝ) (hx : ∀ i,0≤x i) : 0 ≤ B A x x := by
    have h := co 1 (by decide) (pureV (fun _ : Fin 1 => x)) (fun s => prod_nonneg (fun k _ => hx _))
    simpa [pureB] using h
  obtain ⟨z,hz⟩ : ∃ z, B A z z < 0 := by
    by_contra! h
    apply hps
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hs, fun z => ?_⟩
    simpa [B,Matrix.mulVec,dotProduct, mul_sum,mul_assoc] using h z
  push_neg at hentry
  obtain ⟨i,j,hij⟩ := hentry
  let x (l : Fin d) := max (z l) 0
  let y (l : Fin d) := max (-z l) 0
  have hx (l : Fin d) : 0 ≤ x l := le_max_right _ _
  have hy (l : Fin d) : 0 ≤ y l := le_max_right _ _
  have eq : z = x-y := by
    funext l; change z l = max (z l) 0 - max (-z l) 0
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [eq,minus,symm hs x y] at hz
  let a := B A x x
  let b := B A x y
  let c := B A y y
  have ac : 0 ≤ a := base _ hx
  have cc : 0 ≤ c := base _ hy
  change a-b-b+c < 0 at hz
  have bp : 0 < b := by linarith
  have gap : a*c < b^2 := by
    nlinarith [sq_nonneg (a-c),mul_pos (show 0 < 2*b-(a+c) by linarith) (show 0 < 2*b+(a+c) by linarith)]
  have uNon (i j : Fin d) : 0 ≤ unitV i j := by simp [unitV]; split_ifs <;> norm_num
  have allm (m : ℕ) : 0 ≤ (A i i + A j j)*(a*c/b^2)^m + 2*A i j := by
    let X := pureV (blocks m (unitV i) x y)
    let Y := pureV (blocks m (unitV j) y x)
    have hh := co (m+m+1) (by omega) (X+Y) (fun s => add_nonneg
      (positive m (uNon i) hx hy s) (positive m (uNon j) hy hx s))
    rw [plus] at hh
    dsimp only [X,Y] at hh
    simp only [blockB,unitsB,symm hs x y,hs.apply i j] at hh
    change 0 ≤ A i i*(a*c)^m + A i j*(b*b)^m + A i j*(b*b)^m + A j j*(c*a)^m at hh
    rw [mul_comm c a,← sq] at hh
    rw [div_pow]
    have pos : 0 < (b^2)^m := by positivity
    apply (nonneg_of_mul_nonneg_left (b := (b^2)^m) _ pos)
    field_simp
    linarith
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (mul_nonneg ac cc) (sq_nonneg b))
    ((div_lt_one (by positivity : 0 < b^2)).mpr (by simpa using gap))
  have res : 0 ≤ 2*A i j := by
    apply ge_of_tendsto (x := atTop) (f := fun m => (A i i+A j j)*(a*c/b^2)^m + 2*A i j) _ (Eventually.of_forall allm)
    simpa using (lim.const_mul (A i i+A j j)).add_const (2*A i j)
  linarith
