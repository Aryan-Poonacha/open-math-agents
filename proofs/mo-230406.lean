import OMAStatements.S_mo_230406

namespace SignedMatrices
open scoped commutatorElement
variable {U G : Type*} [CommGroup U] [Group G]
variable (f : U →* G) (s : U →* U) (j : G)
variable (hj : j*j=1) (swap : ∀ a, j*f a = f (s a)*j)

private lemma even_even (a b : U) : f a * f b = f (a*b) := (f.map_mul _ _).symm
private lemma even_odd (a b : U) : f a * (f b*j) = f (a*b)*j := by rw [map_mul, mul_assoc]
include swap in
private lemma odd_even (a b : U) : f a*j * f b = f (a*s b)*j := by
  rw [mul_assoc, swap, map_mul, mul_assoc]
include hj swap in
private lemma odd_odd (a b : U) : f a*j * (f b*j) = f (a*s b) := by
  rw [← mul_assoc, odd_even f s j swap, mul_assoc, hj, mul_one]

/-- The two matrix families have the normal forms f(a) and f(a)j. -/
def signed : Subgroup G where
  carrier := {g | ∃ a, g = f a ∨ g = f a*j}
  one_mem' := ⟨1, Or.inl f.map_one.symm⟩
  mul_mem' := by
    rintro x y ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩
    · exact ⟨_, Or.inl (even_even f a b)⟩
    · exact ⟨_, Or.inr (even_odd f j a b)⟩
    · exact ⟨_, Or.inr (odd_even f s j swap a b)⟩
    · exact ⟨_, Or.inl (odd_odd f s j hj swap a b)⟩
  inv_mem' := by
    rintro x ⟨a, rfl | rfl⟩
    · exact ⟨a⁻¹, Or.inl (f.map_inv a).symm⟩
    · have hj' : j⁻¹ = j := by calc j⁻¹ = j⁻¹*(j*j) := by rw [hj, mul_one]
                                     _ = j := by group
      exact ⟨s a⁻¹, Or.inr (by rw [mul_inv_rev, hj', ← map_inv, swap])⟩

private lemma comm_eq {x y z : G} (h : x*y=z*(y*x)) : ⁅x,y⁆=z := by
  rw [commutatorElement_def, h]
  group

/-- The image of a ↦ a / s(a) is the full commutator subgroup. -/
lemma derived (g : G) : g ∈ ⁅signed f s j hj swap, signed f s j hj swap⁆ ↔
    ∃ a : U, g = f (a / s a) := by
  let D : U →* G := f.comp (MonoidHom.id U / s)
  have hd (a : U) : D a = f (a / s a) := rfl
  constructor
  · intro hg
    have leD : ⁅signed f s j hj swap, signed f s j hj swap⁆ ≤ D.range := by
      apply Subgroup.commutator_le.mpr
      rintro _ ⟨a, rfl | rfl⟩ _ ⟨b, rfl | rfl⟩
      · refine ⟨1, (comm_eq ?_).symm⟩
        rw [map_one, one_mul, even_even, even_even, mul_comm a b]
      · refine ⟨a, (comm_eq ?_).symm⟩
        rw [hd, even_odd, odd_even f s j swap, even_odd]
        congr 2
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · refine ⟨b⁻¹, (comm_eq ?_).symm⟩
        rw [hd, odd_even f s j swap, even_odd, even_odd]
        congr 2
        rw [map_inv]
        simp [div_eq_mul_inv, mul_comm]
      · refine ⟨a/b, (comm_eq ?_).symm⟩
        rw [hd, odd_odd f s j hj swap, odd_odd f s j hj swap, even_even]
        congr 1
        rw [map_div]
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨a, ha⟩ := leD hg
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    have h : ⁅f a,j⁆ = f (a / s a) := by
      apply comm_eq
      rw [swap, even_odd]
      simp
    rw [← h]
    apply Subgroup.commutator_mem_commutator
    · exact ⟨a, Or.inl rfl⟩
    · exact ⟨1, Or.inr (by simp)⟩
end SignedMatrices

namespace CartanMatrices
open Matrix QuadraticAlgebra
variable {R : Type*} [CommRing R]
abbrev Q (ε : R) := QuadraticAlgebra R ε 0
abbrev GL₂ (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

def mat (ε a b : R) : Matrix (Fin 2) (Fin 2) R := !![a,b*ε; b,a]
def diag : Matrix (Fin 2) (Fin 2) R := !![1,0; 0,-1]

lemma diag_sq : (diag : Matrix (Fin 2) (Fin 2) R) * diag = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

def J : GL₂ R := ⟨diag, diag, diag_sq, diag_sq⟩

lemma jj : (J : GL₂ R)*J = 1 := Units.ext diag_sq

def regular (ε : R) : Q ε →* Matrix (Fin 2) (Fin 2) R where
  toFun z := mat ε z.re z.im
  map_one' := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [mat]
  map_mul' z w := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def rho (ε : R) : (Q ε)ˣ →* GL₂ R := Units.map (regular ε)
def conjugate (ε : R) : (Q ε)ˣ →* (Q ε)ˣ := (starMulAut).toMonoidHom

lemma mat_diag (ε a b : R) : mat ε a b * diag = !![a, -b*ε; b, -a] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [mat, diag, Matrix.mul_apply, Fin.sum_univ_two]

lemma action (ε : R) (c : (Q ε)ˣ) : J * rho ε c = rho ε (conjugate ε c) * J := by
  apply Units.ext
  change diag * mat ε c.val.re c.val.im = mat ε (star c.val).re (star c.val).im * diag
  rw [mat_diag]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [mat, diag, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_mat (ε a b : R) : (mat ε a b).det = a^2 - ε*b^2 := by
  simp [mat, Matrix.det_fin_two]
  ring

lemma unit_of_pure (ε a b : R) (g : GL₂ R) (hg : g.val = mat ε a b) :
    ∃ c : (Q ε)ˣ, g = rho ε c := by
  let z : Q ε := ⟨a,b⟩
  have hnorm : z.norm = g.val.det := by
    rw [hg, det_mat, QuadraticAlgebra.norm_def]
    dsimp [z]
    ring
  have hu : IsUnit z := isUnit_iff_norm_isUnit.mpr (hnorm ▸ g.det.isUnit)
  obtain ⟨c,hc⟩ := hu
  refine ⟨c, Units.ext ?_⟩
  change g.val = mat ε c.val.re c.val.im
  rw [hc]
  exact hg

def target (ε a b u : R) := mat ε (u*(a^2+ε*b^2)) (u*(2*a*b))

lemma target_mul (ε a b u : R) (hu : (a^2-ε*b^2)*u = 1) :
    target ε a b u * mat ε a (-b) = mat ε a b := by
  let d := (a^2-ε*b^2)*u
  calc target ε a b u * mat ε a (-b) = mat ε (a*d) (b*d) := by
         ext i k
         fin_cases i <;> fin_cases k <;> simp [target, mat, Matrix.mul_apply, Fin.sum_univ_two, d] <;> ring
       _ = _ := by simp [d,hu]

lemma target_val (ε : R) (c : (Q ε)ˣ) (u : R)
    (hu : (c.val.re^2-ε*c.val.im^2)*u = 1) :
    (rho ε (c / conjugate ε c)).val = target ε c.val.re c.val.im u := by
  let v := rho ε (conjugate ε c)
  have hc : v.val = mat ε c.val.re (-c.val.im) := by
    change mat ε (star c.val).re (star c.val).im = _
    simp
  have h := target_mul ε c.val.re c.val.im u hu
  rw [← hc] at h
  change _ = target ε c.val.re c.val.im u
  rw [div_eq_mul_inv, map_mul, map_inv, Units.val_mul]
  change (rho ε c).val * v⁻¹.val = _
  calc (rho ε c).val * v⁻¹.val = (target ε c.val.re c.val.im u * v.val) * v⁻¹.val := by rw [h]; rfl
       _ = _ := by simp [mul_assoc]

end CartanMatrices

namespace CartanMatrices
open Matrix QuadraticAlgebra OMA.S_mo_230406 SignedMatrices
variable {R : Type*} [CommRing R]

lemma subgroup_eq (ε : R) : H ε = signed (rho ε) (conjugate ε) J jj (action ε) := by
  apply le_antisymm
  · unfold H
    rw [Subgroup.closure_le]
    rintro g ⟨a,b,h | h⟩
    · obtain ⟨c,hc⟩ := unit_of_pure ε a b g h
      exact ⟨c, Or.inl hc⟩
    · have hmat : (g * J).val = mat ε a (-b) := by
        change g.val * diag = _
        rw [h]
        ext i k
        fin_cases i <;> fin_cases k <;> simp [diag, mat, Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨c,hc⟩ := unit_of_pure ε a (-b) (g*J) hmat
      exact ⟨c, Or.inr (by rw [← hc, mul_assoc, jj, mul_one])⟩
  · rintro _ ⟨c, rfl | rfl⟩
    · exact Subgroup.subset_closure ⟨c.val.re,c.val.im, Or.inl rfl⟩
    · apply Subgroup.subset_closure
      refine ⟨c.val.re, -c.val.im, Or.inr ?_⟩
      change mat ε c.val.re c.val.im * diag = _
      simp [mat_diag]

end CartanMatrices

open CartanMatrices OMA.S_mo_230406 QuadraticAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n _ ε g
  rw [subgroup_eq, SignedMatrices.derived]
  constructor
  · rintro ⟨c, rfl⟩
    let d := Units.map (QuadraticAlgebra.norm : Q ε →* ZMod (p^n)) c
    have heq : c.val.re^2 - ε*c.val.im^2 = d.val := by
      change _ = QuadraticAlgebra.norm c.val
      rw [QuadraticAlgebra.norm_def]
      ring
    have hd : (c.val.re^2-ε*c.val.im^2)*d⁻¹.val = 1 := heq ▸ d.val_inv
    exact ⟨c.val.re,c.val.im,d⁻¹.val,hd,target_val ε c _ hd⟩
  · rintro ⟨a,b,u,hu,hg⟩
    let z : Q ε := ⟨a,b⟩
    have hz : IsUnit z := by
      apply isUnit_iff_norm_isUnit.mpr
      apply isUnit_iff_exists_inv.mpr
      refine ⟨u, ?_⟩
      convert hu using 2
      simp [z, QuadraticAlgebra.norm_def]
      ring
    obtain ⟨c,hc⟩ := hz
    refine ⟨c, Units.ext ?_⟩
    have hd : (c.val.re^2-ε*c.val.im^2)*u = 1 := by rw [hc]; exact hu
    rw [target_val ε c u hd, hc]
    exact hg
