import Mathlib

/-!
# Convergence of Hahn series
Source: https://mathoverflow.net/questions/390702
Credit: @Aryan-Poonacha
Q1: For classic power series, non-absolute convergence only happens at the boundary
of the convergence domain, which has Lebesgue measure 0. Does the same happen
for P_f with nontrivial convergence set?
I omit Q2 about shapes and path-disconnected domains. No accepted answer on
2026-11-29 UTC. A comment suggests close exponents for positive real arguments.
The counterexample on an open complex neighborhood and its proof here are my own.
Index zero represents the source's first term. Convergence uses ordered partial sums on the principal slit plane.
A nontrivial convergence set contains two distinct points, and its boundary is taken in the complex plane.
-/

namespace OMA.S_mo_390702

open Filter Set MeasureTheory
open scoped BigOperators Topology

noncomputable def term (f : ℕ ≃ {q : ℚ // 0 < q}) (c : ℕ → ℂ)
    (z : ℂ) (n : ℕ) : ℂ :=
  c n * z ^ ((f n).val : ℂ)

def convSet (f : ℕ ≃ {q : ℚ // 0 < q}) (c : ℕ → ℂ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧ ∃ s : ℂ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term f c z n) atTop (𝓝 s)}

theorem main :
    ∀ (f : ℕ ≃ {q : ℚ // 0 < q}) (c : ℕ → ℂ),
      (convSet f c).Nontrivial →
        ((∀ z ∈ convSet f c, (¬ Summable (fun n : ℕ => ‖term f c z n‖)) →
            z ∈ frontier (convSet f c)) ∧
          volume (frontier (convSet f c)) = 0) := by
  sorry

end OMA.S_mo_390702
