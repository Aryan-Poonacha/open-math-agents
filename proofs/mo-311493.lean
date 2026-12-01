import OMAStatements.S_mo_311493
open OMA.S_mo_311493
namespace Braid311

def J (s : ℤ) (a b : Fin 2) : ℤ := if a=b then 1 else if a=0 then s else 0
def c (s : ℤ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun a b => -(J s a.1 b.2 * J s a.2 b.1)

theorem unitC : IsUnit (c 1) := by
  refine ⟨⟨c 1,c (-1),?_,?_⟩,rfl⟩
  all_goals decide

set_option maxHeartbeats 5000000 in
theorem satisfies : braidAt (n:=3) (c 1) 0 * braidAt (n:=3) (c 1) 1 * braidAt (n:=3) (c 1) 0 =
    braidAt (n:=3) (c 1) 1 * braidAt (n:=3) (c 1) 0 * braidAt (n:=3) (c 1) 1 := by decide

def x (v : Fin 2 → Fin 2) : ℤ := if v 0 ≠ v 1 then 1 else 0
def y (v : Fin 2 → Fin 2) : ℤ := if v 0 = 0 ∧ v 1 = 0 then -2 else 0

theorem first : (1+braidAt (n:=2) (c 1) 0).mulVec x = y := by decide
theorem second : (1+braidAt (n:=2) (c 1) 0).mulVec y = 0 := by decide

theorem change_base {d n : ℕ} (m : Matrix (Fin d × Fin d) (Fin d × Fin d) ℤ) (i : ℕ) :
    (Int.castRingHom ℂ).mapMatrix (braidAt (n:=n) m i) =
      braidAt (n:=n) ((Int.castRingHom ℂ).mapMatrix m) i := by
  ext u w
  by_cases hi : i+1<n <;> by_cases hj : ∀ j : Fin n, j.val ≠ i → j.val ≠ i+1 → u j=w j <;>
    simp [RingHom.mapMatrix_apply,braidAt,hi,hj]

theorem mapVec {n : Type*} [Fintype n] [DecidableEq n] (m : Matrix n n ℤ) (v : n → ℤ) :
    ((Int.castRingHom ℂ).mapMatrix m).mulVec (fun j => (v j : ℂ)) =
      fun j => (m.mulVec v j : ℂ) := by
  ext j
  simp [RingHom.mapMatrix_apply, Matrix.mulVec, dotProduct]

lemma shuffleTwo {d : ℕ} (m : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    shuffle m 2 = (2:ℂ)⁻¹ • (1 + braidAt (n:=2) m 0) := by
  classical
  let s := adjSwap 2 0
  have hs : s ≠ 1 := by decide +revert
  have hnil : IsWord 2 1 [] := by simp [IsWord]
  have hred : IsReducedWord 2 1 [] := ⟨hnil,by simp⟩
  have hone : Classical.epsilon (IsReducedWord 2 1) = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ((Classical.epsilon_spec ⟨_,hred⟩).2 [] hnil))
  have hsing : IsWord 2 s [0] := by simp [IsWord,s]
  have hmin (l : List ℕ) (hl : IsWord 2 s l) : 0 < l.length := by
    cases l with
    | nil => exact False.elim (hs (by simpa [IsWord,eq_comm] using hl))
    | cons => simp
  have hred' : IsReducedWord 2 s [0] := ⟨hsing,fun l hl => hmin l hl⟩
  let l := Classical.epsilon (IsReducedWord 2 s)
  have hl : IsReducedWord 2 s l := Classical.epsilon_spec ⟨_,hred'⟩
  have hlen := hl.2 [0] hsing
  have hlen' := hmin l hl.1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show l.length=1 by simp at hlen; omega)
  have hlt := hl.1.1 a (by simp [ha])
  have ha0 : a=0 := by omega
  have htwo : Classical.epsilon (IsReducedWord 2 s) = [0] := by simpa [ha0] using ha
  have hall : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1,s} := by dsimp only [s]; decide
  simp [shuffle, hall, hs, Ne.symm hs, lift, hone, htwo,Nat.factorial]

end Braid311
open Braid311 in
theorem OMA.disproof : ¬(type_of% @OMA.S_mo_311493.main) := by
  classical
  intro h
  let f := Int.castRingHom ℂ
  let m := f.mapMatrix (c 1)
  have hu : IsUnit m := unitC.map f.mapMatrix
  have hrel := congrArg f.mapMatrix satisfies
  simp only [f,map_mul,change_base] at hrel
  let M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := 1+braidAt m 0
  let X (j : Fin 2 → Fin 2) := (x j : ℂ)
  let Y (j : Fin 2 → Fin 2) := (y j : ℂ)
  have hM : f.mapMatrix (1+braidAt (n:=2) (c 1) 0) = M := by
    simp only [M,m,f,map_add,map_one,change_base]
  have hX : M.mulVec X = Y := by
    rw [←hM]
    exact (mapVec _ x).trans (congrArg (fun v : (Fin 2 → Fin 2) → ℤ => fun j => (v j : ℂ)) first)
  have hY : M.mulVec Y = 0 := by
    rw [←hM]
    refine (mapVec _ y).trans ((congrArg (fun v : (Fin 2 → Fin 2) → ℤ => fun j => (v j : ℂ)) second).trans ?_)
    funext j
    exact Int.cast_zero
  have hbad := (h 2 m hu hrel 2 X).mpr
  rw [shuffleTwo] at hbad
  change (((2:ℂ)⁻¹ • M)^2).mulVec X = 0 → ((2:ℂ)⁻¹ • M).mulVec X = 0 at hbad
  have hz := hbad (by simp [pow_two,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,hX,hY])
  rw [Matrix.smul_mulVec,hX] at hz
  have hh := congrFun hz (fun _ => 0)
  norm_num [Y,y,Pi.smul_apply,smul_eq_mul] at hh
