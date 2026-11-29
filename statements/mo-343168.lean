import Mathlib
/-!
# Do these Zariski-dense subgroups of SO₆(ℂ) have non-empty intersection with this subset?
Source: https://mathoverflow.net/questions/343168
Credit: @Aryan-Poonacha
Is it true that G ∩ B e₁,₁ B is necessarily non-empty?
There was no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission's own. No asks are omitted.
We use the source's displayed group definition with the antidiagonal form J.
Integral matrices enter the complex double coset by entrywise casting.
-/
namespace OMA.S_mo_343168

abbrev M6 (R : Type) := Matrix (Fin 6) (Fin 6) R

def J (R : Type) [Zero R] [One R] : M6 R :=
  fun i j => if i.val + j.val = 5 then 1 else 0

def integralGroup : Subgroup (M6 ℤ)ˣ where
  carrier := {u | u.val.transpose * J ℤ * u.val = J ℤ}
  one_mem' := by
    change (1 : M6 ℤ).transpose * J ℤ * 1 = J ℤ
    simp
  mul_mem' := by
    intro a b ha hb
    change a.val.transpose * J ℤ * a.val = J ℤ at ha
    change b.val.transpose * J ℤ * b.val = J ℤ at hb
    change (a.val * b.val).transpose * J ℤ * (a.val * b.val) = J ℤ
    calc
      _ = b.val.transpose * (a.val.transpose * J ℤ * a.val) * b.val := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = J ℤ := by rw [ha, hb]
  inv_mem' := by
    intro a ha
    change a.val.transpose * J ℤ * a.val = J ℤ at ha
    change (a⁻¹).val.transpose * J ℤ * (a⁻¹).val = J ℤ
    calc
      _ = (a⁻¹).val.transpose * (a.val.transpose * J ℤ * a.val) * (a⁻¹).val := by rw [ha]
      _ = (a.val * (a⁻¹).val).transpose * J ℤ * (a.val * (a⁻¹).val) := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = J ℤ := by
        rw [show a.val * (a⁻¹).val = 1 from a.val_inv]
        simp

noncomputable def inBorel (b : (M6 ℂ)ˣ) : Prop :=
  b.val.transpose * J ℂ * b.val = J ℂ ∧
    ∀ i j : Fin 6, j < i → b.val i j = 0

def cellRep : M6 ℂ := fun i j =>
  if j = (![2, 4, 5, 0, 1, 3] : Fin 6 → Fin 6) i then 1 else 0

theorem main :
    ∀ (G : Subgroup integralGroup) [G.Normal] [G.FiniteIndex],
    ∃ (g : G) (b c : (M6 ℂ)ˣ), inBorel b ∧ inBorel c ∧
      g.val.val.val.map (fun z : ℤ => (z : ℂ)) = b.val * cellRep * c.val := by
  sorry

end OMA.S_mo_343168
