import Mathlib
/-!
# Does a transitive group action on an infinite locally finite graph have to move most points?
Source: https://mathoverflow.net/questions/511411
More precisely, for any $\gamma \in \Gamma$ and $x \in V(G)$ with $\gamma x \neq x$, is there a $z \in Z$ that is close to $x$ (say $d(x,z) < cL$ for some constant $c$ independent of $L$ and $\gamma$) and $\gamma z \neq z$?
The closing request about tree automorphism methods is omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Z ranges over inclusion-maximal sets at pairwise graph distance at least L.
We use positive real scales and a uniform constant for the chosen transitive subgroup.
-/
namespace OMA.S_mo_511411

universe u

theorem main :
    ¬ (∀ (V : Type u) [Infinite V] (G : SimpleGraph V),
      G.Connected → (∀ x : V, (G.neighborSet x).Finite) →
      (∀ x y : V, ∃ g : G ≃g G, g x = y) →
      ∃ Γ : Subgroup (Equiv.Perm V),
        (∀ g : Equiv.Perm V, g ∈ Γ → ∀ x y : V,
          G.Adj (g x) (g y) ↔ G.Adj x y) ∧
        (∀ x y : V, ∃ g : Equiv.Perm V, g ∈ Γ ∧ g x = y) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∀ Z : Set V,
          Maximal (fun S : Set V =>
            S.Pairwise (fun v w => L ≤ (G.dist v w : ℝ))) Z →
          ∀ g : Equiv.Perm V, g ∈ Γ → ∀ x : V, g x ≠ x →
            ∃ z ∈ Z, (G.dist x z : ℝ) < c * L ∧ g z ≠ z) := by
  sorry

end OMA.S_mo_511411
