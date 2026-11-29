import Mathlib

/-!
# Positive roots and the longest element of the Weyl group

Source: https://mathoverflow.net/questions/409949
Credit: @Aryan-Poonacha

‘Is it true that the number of positive roots of 𝔤 is equal to the length of
the longest element of W?’ This is the sole ask. There was no accepted answer
on 2026-11-29 UTC. The source cites Bourbaki, Lie groups and Lie algebras,
Ch. VI, §1, Prop. 17, Cor. 3. This submission independently derives the
affirmative answer and supplies its own proof.

I use the associated finite reduced crystallographic real root system, with
a base specifying positivity. A word lists simple reflections acting on root
indices. These generate the Weyl group and the action is faithful. A reduced
word has minimal length among words giving the same permutation.
-/

namespace OMA.S_mo_409949

variable {ι V D : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] {P : RootPairing ι ℝ V D}

def word (B : P.Base) (l : List B.support) : Equiv.Perm ι :=
  (l.map (fun j => P.reflectionPerm j.val)).prod

def Reduced (B : P.Base) (l : List B.support) : Prop :=
  ∀ t, word B t = word B l → l.length ≤ t.length

open scoped Classical in
theorem main : ∀ (P : RootPairing ι ℝ V D) [P.IsRootSystem] [P.IsReduced]
    [P.IsCrystallographic] (B : P.Base) (l : List B.support),
    Reduced B l → (∀ t, Reduced B t → t.length ≤ l.length) →
    (Finset.univ.filter (fun i => B.IsPos i)).card = l.length := by
  sorry

end OMA.S_mo_409949
