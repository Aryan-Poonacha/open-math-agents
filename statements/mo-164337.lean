import Mathlib

/-!
# Maximum number of facets of a transpose one-norm ball
Source: https://mathoverflow.net/questions/164337
Credit: @Aryan-Poonacha

“How many facets can the polytope $ \{x\in\RR^n\ :\ \|D^T x\|_1\leq 1\}$ have?”
The question had no accepted answer on 2026-11-29. The columns of D are
linear functionals on real coordinate space. A facet has a unique supporting equation
u(x) = 1 because the origin is in the interior. Its contact points span
the ambient vector space exactly when their affine span is this hyperplane.
The question also asks about infinity-norm representations and vertices.
Here I answer the facet question.
-/

noncomputable section
namespace OMA.S_mo_164337
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := V n →ₗ[ℝ] ℝ

def gauge {n p : ℕ} (D : Fin p → Form n) (x : V n) : ℝ := ∑ i, |D i x|

def Facet {n p : ℕ} (D : Fin p → Form n) (u : Form n) : Prop :=
  (∀ x, gauge D x ≤ 1 → u x ≤ 1) ∧
    Submodule.span ℝ {x : V n | gauge D x ≤ 1 ∧ u x = 1} = ⊤

def facetCount {n p : ℕ} (D : Fin p → Form n) := Nat.card {u // Facet D u}

theorem main : ∀ (n p : ℕ), 0 < n → n ≤ p →
    IsGreatest {c : ℕ | ∃ D : Fin p → Form n,
      Function.Injective (fun (x : V n) i => D i x) ∧ facetCount D = c}
      (2 * ∑ j ∈ Finset.range n, (p-1).choose j) := by
  sorry
end OMA.S_mo_164337
